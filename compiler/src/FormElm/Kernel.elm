module FormElm.Kernel exposing
    ( Quantity(..)
    , Level(..)
    , Term(..)
    , RecApp
    , Value(..)
    , Closure(..)
    , Neutral(..)
    , IndDecl
    , CtorDecl
    , DefDecl
    , VerifiedEnv
    , KernelError(..)
    , emptyEnv
    , checkInductive
    , checkDef
    , checkTheorem
    , lookupInd
    , lookupCtor
    , lookupDef
    , listTheorems
    , listDefs
    , eval
    , whnf
    , convert
    , infer
    , errorToString
    , imax
    , levelSucc
    , levelLeq
    )

{-| The tiny standalone Trusted Kernel for FormElm (Phase 2 Hardened).

This module is the ONLY trusted logical checker in FormElm. `VerifiedEnv` is
opaque: declarations enter it strictly through `checkInductive`, `checkDef`,
and `checkTheorem`. There is NO `addAxiom` function and NO general `Match` or
`Fix` construct: all pattern matching and recursion elaborate outside the
kernel into applications of primitive checked recursors (`Rec`).

Soundness invariants enforced here:

  1. Fixed non-cumulative universe hierarchy (`Prop = Sort 0`, `Type n = Sort (n + 1)`)
     with Lean's `imax` rule for `Pi` and constructor field universe bounds
     (blocking Hurkens' paradox).
  2. Strict positivity AND uniform recursive parameters on inductive types
     (checking `ctor.args`, `decl.indices`, and `ctor.indexArgs`, blocking
     `Knot`, `Contra`/`Negative`, nonuniform `D a = Step (D Bool)`, and
     indexed-negative `P`/`Evil`).
  3. `Prop` proof irrelevance ONLY at inhabited `Prop` types (never equating
     two distinct propositions `P, Q : Prop`) plus the large-elimination
     restriction (only `Empty` and `Eq` eliminate from `Prop` into `Type`).
  4. QTT `0` relevance checking (`Computational` vs `Erased` modes) including
     preserving recursive-field quantity on IH binders (so `QZero` fields
     produce `QZero` IHs).
  5. Fuel-propagating, Result-returning evaluation and type-directed WHNF
     conversion with ZERO synthetic error values (`OutOfFuel` always fails).

-}

import Dict exposing (Dict)
import Set exposing (Set)



-- ====== CORE SYNTAX (DE BRUIJN INDICES) ======


type Quantity
    = QZero
    | QMany


type Level
    = LProp
    | LType Int


type Term
    = Var Int
    | Global String
    | Sort Level
    | Pi Quantity String Term Term
    | Lam Quantity String Term Term
    | App Term Term
    | Let String Term Term Term
    | Rec RecApp


type alias RecApp =
    { indName : String
    , motiveLevel : Level
    , params : List Term
    , motive : Term
    , minors : List Term
    , indices : List Term
    , major : Term
    }



-- ====== SEMANTIC VALUES (DE BRUIJN LEVELS, EXPLICIT CLOSURES) ======


type Value
    = VSort Level
    | VPi Quantity String Value Closure
    | VLam Quantity String Value Closure
    | VCtor String (List Value)
    | VInd String (List Value)
    | VNeutral Neutral


type Closure
    = Closure (List Value) Term


type Neutral
    = NVar Int
    | NGlobal String
    | NApp Neutral Value
    | NRec
        { indName : String
        , motiveLevel : Level
        , params : List Value
        , motive : Value
        , minors : List Value
        , indices : List Value
        , major : Neutral
        }



-- ====== DECLARATIONS & OPAQUE VERIFIED ENVIRONMENT ======


type alias CtorDecl =
    { name : String
    , args : List ( Quantity, String, Term )
    , indexArgs : List Term
    }


type alias IndDecl =
    { name : String
    , params : List ( Quantity, String, Term )
    , indices : List ( Quantity, String, Term )
    , resultLevel : Level
    , ctors : List CtorDecl
    }


type alias DefDecl =
    { name : String
    , ty : Term
    , body : Term
    , transparent : Bool
    }


type alias CheckedInd =
    { decl : IndDecl
    , allowLargeElim : Bool
    , erasedMajor : Bool
    , paramStrictlyPositive : List Bool
    }


type alias CtorInfo =
    { indName : String
    , ctorIndex : Int
    , ctor : CtorDecl
    }


type VerifiedEnv
    = VerifiedEnv
        { inductives : Dict String CheckedInd
        , ctors : Dict String CtorInfo
        , defs : Dict String DefDecl
        , theorems : Dict String Term
        }


type Mode
    = Computational
    | Erased


type alias CtxEntry =
    { name : String
    , qty : Quantity
    , ty : Value
    , defVal : Maybe Value
    }


type alias Ctx =
    { depth : Int
    , entries : List CtxEntry
    , envVals : List Value
    }


emptyCtx : Ctx
emptyCtx =
    { depth = 0
    , entries = []
    , envVals = []
    }


extendCtx : String -> Quantity -> Value -> Maybe Value -> Ctx -> Ctx
extendCtx name qty ty maybeVal ctx =
    let
        v =
            case maybeVal of
                Just val ->
                    val

                Nothing ->
                    VNeutral (NVar ctx.depth)
    in
    { depth = ctx.depth + 1
    , entries = { name = name, qty = qty, ty = ty, defVal = maybeVal } :: ctx.entries
    , envVals = v :: ctx.envVals
    }



-- ====== ERRORS ======


type KernelError
    = DuplicateGlobal String
    | UnknownGlobal String
    | UnboundVar Int
    | InvalidUniverseLevel Int
    | ExpectedSort String
    | ExpectedPi String
    | TypeMismatch String
    | QuantityMismatch String
    | ErasedVarUsedInComputational String
    | NonPositiveOccurrence String String
    | NonUniformRecursiveParam String String
    | ConstructorUniverseTooLarge String String
    | LargeEliminationForbidden String
    | InvalidRecursorArity String
    | TheoremMustBeProp String
    | OutOfFuel


errorToString : KernelError -> String
errorToString err =
    case err of
        DuplicateGlobal name ->
            "KernelError: duplicate global '" ++ name ++ "'"

        UnknownGlobal name ->
            "KernelError: unknown global '" ++ name ++ "'"

        UnboundVar idx ->
            "KernelError: unbound de Bruijn index " ++ String.fromInt idx

        InvalidUniverseLevel n ->
            "KernelError: invalid universe level " ++ String.fromInt n

        ExpectedSort msg ->
            "KernelError: expected a universe Sort: " ++ msg

        ExpectedPi msg ->
            "KernelError: expected a Pi type: " ++ msg

        TypeMismatch msg ->
            "KernelError: type mismatch: " ++ msg

        QuantityMismatch msg ->
            "KernelError: quantity mismatch: " ++ msg

        ErasedVarUsedInComputational name ->
            "KernelError: erased (0-quantity) variable '" ++ name ++ "' used in computational position"

        NonPositiveOccurrence indName ctorName ->
            "KernelError: non-strictly-positive occurrence of '" ++ indName ++ "' in constructor '" ++ ctorName ++ "'"

        NonUniformRecursiveParam indName ctorName ->
            "KernelError: nonuniform recursive parameter for '" ++ indName ++ "' in constructor '" ++ ctorName ++ "'"

        ConstructorUniverseTooLarge indName ctorName ->
            "KernelError: constructor '" ++ ctorName ++ "' of '" ++ indName ++ "' has a field in a universe larger than the inductive"

        LargeEliminationForbidden indName ->
            "KernelError: large elimination from Prop inductive '" ++ indName ++ "' into Type is forbidden"

        InvalidRecursorArity msg ->
            "KernelError: invalid recursor application: " ++ msg

        TheoremMustBeProp name ->
            "KernelError: theorem '" ++ name ++ "' must have a type in Prop"

        OutOfFuel ->
            "KernelError: reduction fuel exhausted during conversion"



-- ====== UNIVERSE ARITHMETIC ======


imax : Level -> Level -> Level
imax u v =
    case v of
        LProp ->
            LProp

        LType vn ->
            case u of
                LProp ->
                    LType vn

                LType un ->
                    LType (max un vn)


levelSucc : Level -> Level
levelSucc l =
    case l of
        LProp ->
            LType 0

        LType n ->
            LType (n + 1)


levelLeq : Level -> Level -> Bool
levelLeq a b =
    case ( a, b ) of
        ( LProp, _ ) ->
            True

        ( LType _, LProp ) ->
            False

        ( LType x, LType y ) ->
            x <= y


levelToString : Level -> String
levelToString l =
    case l of
        LProp ->
            "Prop"

        LType n ->
            "Type " ++ String.fromInt n



-- ====== QUERIES ======


lookupInd : String -> VerifiedEnv -> Maybe IndDecl
lookupInd name (VerifiedEnv env) =
    Dict.get name env.inductives |> Maybe.map .decl


lookupCtor : String -> VerifiedEnv -> Maybe { indName : String, ctorIndex : Int, ctor : CtorDecl }
lookupCtor name (VerifiedEnv env) =
    Dict.get name env.ctors


lookupDef : String -> VerifiedEnv -> Maybe DefDecl
lookupDef name (VerifiedEnv env) =
    Dict.get name env.defs


listTheorems : VerifiedEnv -> List ( String, Term )
listTheorems (VerifiedEnv env) =
    Dict.toList env.theorems


listDefs : VerifiedEnv -> List DefDecl
listDefs (VerifiedEnv env) =
    Dict.values env.defs


hasGlobal : String -> VerifiedEnv -> Bool
hasGlobal name (VerifiedEnv env) =
    Dict.member name env.inductives
        || Dict.member name env.ctors
        || Dict.member name env.defs
        || Dict.member name env.theorems



-- ====== BUILT-IN VERIFIED ENVIRONMENT ======


{-| Initial verified environment containing checked built-in inductives:
`Empty`, `TrueProp`, `Unit`, `Bool`, `Nat`, `List`, `Maybe`, `Result`, `Pair`,
`Eq`, `And`, `Or`, `LeNat`, plus checked definitions `Not`, `LtNat`, `addNat`,
`predNat`, `andBool`, `orBool`, `notBool`, and core `Nat`/`LeNat` theorems.
ONLY `Empty` and `Eq` permit large elimination from `Prop` into `Type`.
-}
emptyEnv : VerifiedEnv
emptyEnv =
    let
        base =
            VerifiedEnv
                { inductives = Dict.empty
                , ctors = Dict.empty
                , defs = Dict.empty
                , theorems = Dict.empty
                }

        addBuiltin allowLarge erasedMajor ind env =
            case checkInductiveInternal allowLarge erasedMajor env ind of
                Ok nextEnv ->
                    nextEnv

                Err _ ->
                    env

        addBuiltinDef def env =
            case checkDef env def of
                Ok nextEnv ->
                    nextEnv

                Err _ ->
                    env

        addBuiltinThm name ty pf env =
            case checkTheorem env name ty pf of
                Ok nextEnv ->
                    nextEnv

                Err _ ->
                    env
    in
    base
        |> addBuiltin True True
            { name = "Empty"
            , params = []
            , indices = []
            , resultLevel = LProp
            , ctors = []
            }
        |> addBuiltin False False
            { name = "TrueProp"
            , params = []
            , indices = []
            , resultLevel = LProp
            , ctors =
                [ { name = "Triv", args = [], indexArgs = [] } ]
            }
        |> addBuiltin False False
            { name = "Unit"
            , params = []
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "TT", args = [], indexArgs = [] } ]
            }
        |> addBuiltin False False
            { name = "Bool"
            , params = []
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "False", args = [], indexArgs = [] }
                , { name = "True", args = [], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "Nat"
            , params = []
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Zero", args = [], indexArgs = [] }
                , { name = "Succ", args = [ ( QMany, "n", Global "Nat" ) ], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "List"
            , params = [ ( QZero, "a", Sort (LType 0) ) ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Nil", args = [], indexArgs = [] }
                , { name = "Cons"
                  , args =
                        [ ( QMany, "h", Var 0 )
                        , ( QMany, "t", App (Global "List") (Var 1) )
                        ]
                  , indexArgs = []
                  }
                ]
            }
        |> addBuiltin False False
            { name = "Maybe"
            , params = [ ( QZero, "a", Sort (LType 0) ) ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Nothing", args = [], indexArgs = [] }
                , { name = "Just", args = [ ( QMany, "x", Var 0 ) ], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "Result"
            , params =
                [ ( QZero, "e", Sort (LType 0) )
                , ( QZero, "a", Sort (LType 0) )
                ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "Err", args = [ ( QMany, "err", Var 1 ) ], indexArgs = [] }
                , { name = "Ok", args = [ ( QMany, "val", Var 0 ) ], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "Pair"
            , params =
                [ ( QZero, "a", Sort (LType 0) )
                , ( QZero, "b", Sort (LType 0) )
                ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "MkPair"
                  , args =
                        [ ( QMany, "fst", Var 1 )
                        , ( QMany, "snd", Var 1 )
                        ]
                  , indexArgs = []
                  }
                ]
            }
        |> addBuiltin True True
            { name = "Eq"
            , params =
                [ ( QZero, "a", Sort (LType 0) )
                , ( QZero, "x", Var 0 )
                ]
            , indices =
                [ ( QZero, "y", Var 1 ) ]
            , resultLevel = LProp
            , ctors =
                [ { name = "Refl"
                  , args = []
                  , indexArgs = [ Var 0 ]
                  }
                ]
            }
        |> addBuiltin False False
            { name = "And"
            , params =
                [ ( QZero, "p", Sort LProp )
                , ( QZero, "q", Sort LProp )
                ]
            , indices = []
            , resultLevel = LProp
            , ctors =
                [ { name = "MkAnd"
                  , args =
                        [ ( QMany, "left", Var 1 )
                        , ( QMany, "right", Var 1 )
                        ]
                  , indexArgs = []
                  }
                ]
            }
        |> addBuiltin False False
            { name = "Or"
            , params =
                [ ( QZero, "p", Sort LProp )
                , ( QZero, "q", Sort LProp )
                ]
            , indices = []
            , resultLevel = LProp
            , ctors =
                [ { name = "OrLeft", args = [ ( QMany, "left", Var 1 ) ], indexArgs = [] }
                , { name = "OrRight", args = [ ( QMany, "right", Var 0 ) ], indexArgs = [] }
                ]
            }
        |> addBuiltin False False
            { name = "LeNat"
            , params = [ ( QMany, "m", Global "Nat" ) ]
            , indices = [ ( QMany, "n", Global "Nat" ) ]
            , resultLevel = LProp
            , ctors =
                [ { name = "LeRefl", args = [], indexArgs = [ Var 0 ] }
                , { name = "LeSucc"
                  , args =
                        [ ( QMany, "k", Global "Nat" )
                        , ( QMany, "h", App (App (Global "LeNat") (Var 1)) (Var 0) )
                        ]
                  , indexArgs = [ App (Global "Succ") (Var 1) ]
                  }
                ]
            }
        |> addBuiltinDef
            { name = "Not"
            , ty = Pi QZero "p" (Sort LProp) (Sort LProp)
            , body = Lam QZero "p" (Sort LProp) (Pi QMany "_" (Var 0) (Global "Empty"))
            , transparent = True
            }
        |> addBuiltinDef
            { name = "LtNat"
            , ty = Pi QMany "m" (Global "Nat") (Pi QMany "n" (Global "Nat") (Sort LProp))
            , body = Lam QMany "m" (Global "Nat") (Lam QMany "n" (Global "Nat") (App (App (Global "LeNat") (App (Global "Succ") (Var 1))) (Var 0)))
            , transparent = True
            }
        |> addBuiltinDef
            { name = "notBool"
            , ty = Pi QMany "b" (Global "Bool") (Global "Bool")
            , body =
                Lam QMany "b" (Global "Bool")
                    (Rec
                        { indName = "Bool"
                        , motiveLevel = LType 0
                        , params = []
                        , motive = Lam QMany "_" (Global "Bool") (Global "Bool")
                        , minors = [ Global "True", Global "False" ]
                        , indices = []
                        , major = Var 0
                        }
                    )
            , transparent = True
            }
        |> addBuiltinDef
            { name = "andBool"
            , ty = Pi QMany "a" (Global "Bool") (Pi QMany "b" (Global "Bool") (Global "Bool"))
            , body =
                Lam QMany "a" (Global "Bool")
                    (Lam QMany "b" (Global "Bool")
                        (Rec
                            { indName = "Bool"
                            , motiveLevel = LType 0
                            , params = []
                            , motive = Lam QMany "_" (Global "Bool") (Global "Bool")
                            , minors = [ Global "False", Var 0 ]
                            , indices = []
                            , major = Var 1
                            }
                        )
                    )
            , transparent = True
            }
        |> addBuiltinDef
            { name = "orBool"
            , ty = Pi QMany "a" (Global "Bool") (Pi QMany "b" (Global "Bool") (Global "Bool"))
            , body =
                Lam QMany "a" (Global "Bool")
                    (Lam QMany "b" (Global "Bool")
                        (Rec
                            { indName = "Bool"
                            , motiveLevel = LType 0
                            , params = []
                            , motive = Lam QMany "_" (Global "Bool") (Global "Bool")
                            , minors = [ Var 0, Global "True" ]
                            , indices = []
                            , major = Var 1
                            }
                        )
                    )
            , transparent = True
            }
        |> addBuiltinDef
            { name = "predNat"
            , ty = Pi QMany "n" (Global "Nat") (Global "Nat")
            , body =
                Lam QMany "n" (Global "Nat")
                    (Rec
                        { indName = "Nat"
                        , motiveLevel = LType 0
                        , params = []
                        , motive = Lam QMany "_" (Global "Nat") (Global "Nat")
                        , minors = [ Global "Zero", Lam QMany "k" (Global "Nat") (Lam QMany "_" (Global "Nat") (Var 1)) ]
                        , indices = []
                        , major = Var 0
                        }
                    )
            , transparent = True
            }
        |> addBuiltinDef
            { name = "addNat"
            , ty = Pi QMany "a" (Global "Nat") (Pi QMany "b" (Global "Nat") (Global "Nat"))
            , body =
                Lam QMany "a" (Global "Nat")
                    (Lam QMany "b" (Global "Nat")
                        (Rec
                            { indName = "Nat"
                            , motiveLevel = LType 0
                            , params = []
                            , motive = Lam QMany "_" (Global "Nat") (Global "Nat")
                            , minors =
                                [ Var 0
                                , Lam QMany "_" (Global "Nat") (Lam QMany "ih" (Global "Nat") (App (Global "Succ") (Var 0)))
                                ]
                            , indices = []
                            , major = Var 1
                            }
                        )
                    )
            , transparent = True
            }
        -- Core zero-axiom Nat/LeNat helper theorems for certified `omega`
        |> addBuiltinThm "leNatZero"
            (Pi QMany "n" (Global "Nat") (App (App (Global "LeNat") (Global "Zero")) (Var 0)))
            (Lam QMany "n" (Global "Nat")
                (Rec
                    { indName = "Nat"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "k" (Global "Nat") (App (App (Global "LeNat") (Global "Zero")) (Var 0))
                    , minors =
                        [ App (Global "LeRefl") (Global "Zero")
                        , Lam QMany "k" (Global "Nat")
                            (Lam QMany "ih" (App (App (Global "LeNat") (Global "Zero")) (Var 0))
                                (App (App (App (Global "LeSucc") (Global "Zero")) (Var 1)) (Var 0))
                            )
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        |> addBuiltinThm "notSuccLeZero"
            (Pi QMany "m" (Global "Nat") (Pi QMany "h" (App (App (Global "LeNat") (App (Global "Succ") (Var 0))) (Global "Zero")) (Global "Empty")))
            (Lam QMany "m" (Global "Nat")
                (Lam QMany "h" (App (App (Global "LeNat") (App (Global "Succ") (Var 0))) (Global "Zero"))
                    (Rec
                        { indName = "LeNat"
                        , motiveLevel = LProp
                        , params = [ App (Global "Succ") (Var 1) ]
                        , motive =
                            Lam QMany "n" (Global "Nat")
                                (Lam QMany "_" (App (App (Global "LeNat") (App (Global "Succ") (Var 2))) (Var 0))
                                    (Rec
                                        { indName = "Nat"
                                        , motiveLevel = LType 0
                                        , params = []
                                        , motive = Lam QMany "_" (Global "Nat") (Sort LProp)
                                        , minors =
                                            [ Global "Empty"
                                            , Lam QMany "_" (Global "Nat") (Lam QMany "_" (Sort LProp) (Global "TrueProp"))
                                            ]
                                        , indices = []
                                        , major = Var 1
                                        }
                                    )
                                )
                        , minors =
                            [ Global "Triv"
                            , Lam QMany "k" (Global "Nat")
                                (Lam QMany "hk" (App (App (Global "LeNat") (App (Global "Succ") (Var 2))) (Var 0))
                                    (Lam QMany "_ih"
                                        (Rec
                                            { indName = "Nat"
                                            , motiveLevel = LType 0
                                            , params = []
                                            , motive = Lam QMany "_" (Global "Nat") (Sort LProp)
                                            , minors =
                                                [ Global "Empty"
                                                , Lam QMany "_" (Global "Nat") (Lam QMany "_" (Sort LProp) (Global "TrueProp"))
                                                ]
                                            , indices = []
                                            , major = Var 1
                                            }
                                        )
                                        (Global "Triv")
                                    )
                                )
                            ]
                        , indices = [ Global "Zero" ]
                        , major = Var 0
                        }
                    )
                )
            )



-- ====== FUEL-PROPAGATING EVALUATION (ZERO SYNTHETIC ERROR VALUES) ======


defaultFuel : Int
defaultFuel =
    20000


{-| Evaluates a term in an environment of semantic values with explicit fuel.
Returns `Err OutOfFuel` or `Err (UnboundVar idx)` on failure — NEVER fabricates
a synthetic neutral value.
-}
eval : VerifiedEnv -> List Value -> Term -> Result KernelError Value
eval env envVals term =
    evalWithFuel defaultFuel env envVals term |> Result.map Tuple.first


evalWithFuel : Int -> VerifiedEnv -> List Value -> Term -> Result KernelError ( Value, Int )
evalWithFuel fuel env envVals term =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case term of
            Var idx ->
                case listGet idx envVals of
                    Just v ->
                        Ok ( v, fuel )

                    Nothing ->
                        Err (UnboundVar idx)

            Global name ->
                Ok ( evalGlobal env name, fuel )

            Sort l ->
                Ok ( VSort l, fuel )

            Pi q name dom cod ->
                evalWithFuel (fuel - 1) env envVals dom
                    |> Result.map (\( dVal, f1 ) -> ( VPi q name dVal (Closure envVals cod), f1 ))

            Lam q name ty body ->
                evalWithFuel (fuel - 1) env envVals ty
                    |> Result.map (\( tVal, f1 ) -> ( VLam q name tVal (Closure envVals body), f1 ))

            App fn arg ->
                evalWithFuel (fuel - 1) env envVals fn
                    |> Result.andThen
                        (\( fnVal, f1 ) ->
                            evalWithFuel f1 env envVals arg
                                |> Result.andThen (\( argVal, f2 ) -> vApp f2 env fnVal argVal)
                        )

            Let _ _ val body ->
                evalWithFuel (fuel - 1) env envVals val
                    |> Result.andThen (\( v, f1 ) -> evalWithFuel f1 env (v :: envVals) body)

            Rec r ->
                evalListWithFuel (fuel - 1) env envVals r.params
                    |> Result.andThen
                        (\( pVals, f1 ) ->
                            evalWithFuel f1 env envVals r.motive
                                |> Result.andThen
                                    (\( mVal, f2 ) ->
                                        evalListWithFuel f2 env envVals r.minors
                                            |> Result.andThen
                                                (\( minVals, f3 ) ->
                                                    evalListWithFuel f3 env envVals r.indices
                                                        |> Result.andThen
                                                            (\( idxVals, f4 ) ->
                                                                evalWithFuel f4 env envVals r.major
                                                                    |> Result.andThen
                                                                        (\( majVal, f5 ) ->
                                                                            evalRec f5 env
                                                                                { indName = r.indName
                                                                                , motiveLevel = r.motiveLevel
                                                                                , params = pVals
                                                                                , motive = mVal
                                                                                , minors = minVals
                                                                                , indices = idxVals
                                                                                , major = majVal
                                                                                }
                                                                        )
                                                            )
                                                )
                                    )
                        )


evalListWithFuel : Int -> VerifiedEnv -> List Value -> List Term -> Result KernelError ( List Value, Int )
evalListWithFuel fuel env envVals terms =
    let
        go f ts acc =
            case ts of
                [] ->
                    Ok ( List.reverse acc, f )

                t :: rest ->
                    evalWithFuel f env envVals t
                        |> Result.andThen (\( v, f1 ) -> go f1 rest (v :: acc))
    in
    go fuel terms []


evalGlobal : VerifiedEnv -> String -> Value
evalGlobal (VerifiedEnv env) name =
    if Dict.member name env.inductives then
        VInd name []

    else if Dict.member name env.ctors then
        VCtor name []

    else
        VNeutral (NGlobal name)


vApp : Int -> VerifiedEnv -> Value -> Value -> Result KernelError ( Value, Int )
vApp fuel env fn arg =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case fn of
            VLam _ _ _ (Closure clEnv body) ->
                evalWithFuel (fuel - 1) env (arg :: clEnv) body

            VInd name args ->
                Ok ( VInd name (args ++ [ arg ]), fuel )

            VCtor name args ->
                Ok ( VCtor name (args ++ [ arg ]), fuel )

            VNeutral neu ->
                Ok ( VNeutral (NApp neu arg), fuel )

            _ ->
                Err (ExpectedPi "cannot apply non-function value")


vAppMany : Int -> VerifiedEnv -> Value -> List Value -> Result KernelError ( Value, Int )
vAppMany fuel env fn args =
    case args of
        [] ->
            Ok ( fn, fuel )

        a :: rest ->
            vApp fuel env fn a
                |> Result.andThen (\( nextFn, f1 ) -> vAppMany f1 env nextFn rest)


evalClosure : Int -> VerifiedEnv -> Closure -> Value -> Result KernelError ( Value, Int )
evalClosure fuel env (Closure clEnv body) arg =
    evalWithFuel (fuel - 1) env (arg :: clEnv) body


{-| Weak-head normal form with explicit fuel, unfolding transparent `DefDecl`s
and reducing stuck `Rec` applications when their major premise reaches a
constructor.
-}
whnf : Int -> VerifiedEnv -> Value -> Result KernelError ( Value, Int )
whnf fuel env val =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case val of
            VNeutral neu ->
                whnfNeutral fuel env neu

            _ ->
                Ok ( val, fuel )


whnfNeutral : Int -> VerifiedEnv -> Neutral -> Result KernelError ( Value, Int )
whnfNeutral fuel ((VerifiedEnv envData) as env) neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case neu of
            NGlobal name ->
                case Dict.get name envData.defs of
                    Just def ->
                        if def.transparent then
                            evalWithFuel (fuel - 1) env [] def.body
                                |> Result.andThen (\( v, f1 ) -> whnf f1 env v)

                        else
                            Ok ( VNeutral neu, fuel )

                    Nothing ->
                        Ok ( VNeutral neu, fuel )

            NApp fn arg ->
                whnfNeutral (fuel - 1) env fn
                    |> Result.andThen
                        (\( fnVal, f1 ) ->
                            case fnVal of
                                VLam _ _ _ cl ->
                                    evalClosure f1 env cl arg
                                        |> Result.andThen (\( res, f2 ) -> whnf f2 env res)

                                VInd name args ->
                                    Ok ( VInd name (args ++ [ arg ]), f1 )

                                VCtor name args ->
                                    Ok ( VCtor name (args ++ [ arg ]), f1 )

                                VNeutral fnNeu ->
                                    Ok ( VNeutral (NApp fnNeu arg), f1 )

                                _ ->
                                    Err (ExpectedPi "cannot apply non-function in WHNF")
                        )

            NRec r ->
                whnfNeutral (fuel - 1) env r.major
                    |> Result.andThen
                        (\( majorVal, f1 ) ->
                            case majorVal of
                                VCtor _ _ ->
                                    evalRec f1 env
                                        { indName = r.indName
                                        , motiveLevel = r.motiveLevel
                                        , params = r.params
                                        , motive = r.motive
                                        , minors = r.minors
                                        , indices = r.indices
                                        , major = majorVal
                                        }
                                        |> Result.andThen (\( res, f2 ) -> whnf f2 env res)

                                VNeutral majorNeu ->
                                    Ok
                                        ( VNeutral
                                            (NRec
                                                { indName = r.indName
                                                , motiveLevel = r.motiveLevel
                                                , params = r.params
                                                , motive = r.motive
                                                , minors = r.minors
                                                , indices = r.indices
                                                , major = majorNeu
                                                }
                                            )
                                        , f1
                                        )

                                _ ->
                                    Err (InvalidRecursorArity ("major premise of '" ++ r.indName ++ ".rec' is not a constructor or neutral"))
                        )

            NVar _ ->
                Ok ( VNeutral neu, fuel )


evalRec :
    Int
    -> VerifiedEnv
    ->
        { indName : String
        , motiveLevel : Level
        , params : List Value
        , motive : Value
        , minors : List Value
        , indices : List Value
        , major : Value
        }
    -> Result KernelError ( Value, Int )
evalRec fuel ((VerifiedEnv envData) as env) r =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case r.major of
            VCtor ctorName ctorAllArgs ->
                case ( Dict.get r.indName envData.inductives, Dict.get ctorName envData.ctors ) of
                    ( Just checkedInd, Just ctorInfo ) ->
                        if ctorInfo.indName /= r.indName then
                            Err (InvalidRecursorArity ("constructor '" ++ ctorName ++ "' does not belong to '" ++ r.indName ++ "'"))

                        else
                            case listGet ctorInfo.ctorIndex r.minors of
                                Nothing ->
                                    Err (InvalidRecursorArity ("missing minor branch for '" ++ ctorName ++ "'"))

                                Just minorFn ->
                                    let
                                        numParams =
                                            List.length checkedInd.decl.params

                                        fieldVals =
                                            List.drop numParams ctorAllArgs
                                    in
                                    buildRecursiveIHs (fuel - 1) env checkedInd.decl r ctorInfo.ctor.args fieldVals
                                        |> Result.andThen
                                            (\( ihVals, f1 ) ->
                                                vAppMany f1 env minorFn (fieldVals ++ ihVals)
                                            )

                    _ ->
                        Err (UnknownGlobal ctorName)

            VNeutral neu ->
                Ok
                    ( VNeutral
                        (NRec
                            { indName = r.indName
                            , motiveLevel = r.motiveLevel
                            , params = r.params
                            , motive = r.motive
                            , minors = r.minors
                            , indices = r.indices
                            , major = neu
                            }
                        )
                    , fuel
                    )

            _ ->
                Err (InvalidRecursorArity ("major premise of '" ++ r.indName ++ ".rec' is not a constructor or neutral"))


buildRecursiveIHs :
    Int
    -> VerifiedEnv
    -> IndDecl
    ->
        { indName : String
        , motiveLevel : Level
        , params : List Value
        , motive : Value
        , minors : List Value
        , indices : List Value
        , major : Value
        }
    -> List ( Quantity, String, Term )
    -> List Value
    -> Result KernelError ( List Value, Int )
buildRecursiveIHs fuel env ind r ctorArgs fieldVals =
    let
        go f args vals envSoFar acc =
            case ( args, vals ) of
                ( ( _, _, argTy ) :: restArgs, fieldVal :: restVals ) ->
                    case isDirectRecArgWithParams ind argTy of
                        Just recIndexTerms ->
                            evalListWithFuel f env envSoFar recIndexTerms
                                |> Result.andThen
                                    (\( recIndexVals, f1 ) ->
                                        evalRec f1 env
                                            { indName = r.indName
                                            , motiveLevel = r.motiveLevel
                                            , params = r.params
                                            , motive = r.motive
                                            , minors = r.minors
                                            , indices = recIndexVals
                                            , major = fieldVal
                                            }
                                            |> Result.andThen
                                                (\( ihVal, f2 ) ->
                                                    go f2 restArgs restVals (fieldVal :: envSoFar) (ihVal :: acc)
                                                )
                                    )

                        Nothing ->
                            go f restArgs restVals (fieldVal :: envSoFar) acc

                _ ->
                    Ok ( List.reverse acc, f )
    in
    go fuel ctorArgs fieldVals (List.reverse r.params) []


isDirectRecArgWithParams : IndDecl -> Term -> Maybe (List Term)
isDirectRecArgWithParams ind ty =
    let
        ( head, args ) =
            unrollApp ty
    in
    case head of
        Global g ->
            if g == ind.name then
                Just (List.drop (List.length ind.params) args)

            else
                Nothing

        _ ->
            Nothing


unrollApp : Term -> ( Term, List Term )
unrollApp term =
    let
        go t acc =
            case t of
                App f a ->
                    go f (a :: acc)

                _ ->
                    ( t, acc )
    in
    go term []



-- ====== TYPE-DIRECTED CONVERSION ======


isPropType : Int -> VerifiedEnv -> Ctx -> Value -> Result KernelError Bool
isPropType fuel ((VerifiedEnv envData) as env) ctx ty =
    if fuel <= 0 then
        Err OutOfFuel

    else
        whnf fuel env ty
            |> Result.andThen
                (\( v, f1 ) ->
                    case v of
                        VSort _ ->
                            Ok False

                        VInd indName _ ->
                            case Dict.get indName envData.inductives of
                                Just ci ->
                                    Ok (ci.decl.resultLevel == LProp)

                                Nothing ->
                                    Ok False

                        VPi q name dom cod ->
                            let
                                nextCtx =
                                    extendCtx name q dom Nothing ctx
                            in
                            evalClosure f1 env cod (VNeutral (NVar ctx.depth))
                                |> Result.andThen (\( codVal, f2 ) -> isPropType f2 env nextCtx codVal)

                        VNeutral neu ->
                            case inferNeutral env ctx neu of
                                Ok (VSort LProp) ->
                                    Ok True

                                Err OutOfFuel ->
                                    Err OutOfFuel

                                _ ->
                                    Ok False

                        _ ->
                            Ok False
                )


convert : Int -> VerifiedEnv -> Ctx -> Value -> Value -> Value -> Result KernelError ()
convert fuel env ctx expectedTy v1 v2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        isPropType fuel env ctx expectedTy
            |> Result.andThen
                (\isP ->
                    if isP then
                        Ok ()

                    else
                        convertNoIrrel fuel env ctx v1 v2
                )


convertNoIrrel : Int -> VerifiedEnv -> Ctx -> Value -> Value -> Result KernelError ()
convertNoIrrel fuel env ctx v1 v2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case ( v1, v2 ) of
            ( VNeutral n1, VNeutral n2 ) ->
                case convertNeutralFast (fuel - 1) env ctx n1 n2 of
                    Ok () ->
                        Ok ()

                    Err OutOfFuel ->
                        Err OutOfFuel

                    Err _ ->
                        whnf (fuel - 1) env v1
                            |> Result.andThen
                                (\( w1, f1 ) ->
                                    whnf f1 env v2
                                        |> Result.andThen (\( w2, f2 ) -> convertWhnf f2 env ctx w1 w2)
                                )

            _ ->
                whnf (fuel - 1) env v1
                    |> Result.andThen
                        (\( w1, f1 ) ->
                            whnf f1 env v2
                                |> Result.andThen (\( w2, f2 ) -> convertWhnf f2 env ctx w1 w2)
                        )


convertWhnf : Int -> VerifiedEnv -> Ctx -> Value -> Value -> Result KernelError ()
convertWhnf fuel env ctx w1 w2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case ( w1, w2 ) of
            ( VSort l1, VSort l2 ) ->
                if l1 == l2 then
                    Ok ()

                else
                    Err (TypeMismatch ("universe mismatch: " ++ levelToString l1 ++ " vs " ++ levelToString l2))

            ( VPi q1 name1 dom1 cod1, VPi q2 _ dom2 cod2 ) ->
                if q1 /= q2 then
                    Err (QuantityMismatch ("Pi binder quantity mismatch on '" ++ name1 ++ "'"))

                else
                    convertNoIrrel (fuel - 1) env ctx dom1 dom2
                        |> Result.andThen
                            (\() ->
                                let
                                    var =
                                        VNeutral (NVar ctx.depth)

                                    nextCtx =
                                        extendCtx name1 q1 dom1 Nothing ctx
                                in
                                evalClosure (fuel - 1) env cod1 var
                                    |> Result.andThen
                                        (\( c1, f1 ) ->
                                            evalClosure f1 env cod2 var
                                                |> Result.andThen (\( c2, f2 ) -> convertNoIrrel f2 env nextCtx c1 c2)
                                        )
                            )

            ( VLam q1 name1 ty1 cl1, VLam q2 _ _ cl2 ) ->
                if q1 /= q2 then
                    Err (QuantityMismatch ("Lambda binder quantity mismatch on '" ++ name1 ++ "'"))

                else
                    let
                        var =
                            VNeutral (NVar ctx.depth)

                        nextCtx =
                            extendCtx name1 q1 ty1 Nothing ctx
                    in
                    evalClosure (fuel - 1) env cl1 var
                        |> Result.andThen
                            (\( b1, f1 ) ->
                                evalClosure f1 env cl2 var
                                    |> Result.andThen (\( b2, f2 ) -> convertNoIrrel f2 env nextCtx b1 b2)
                            )

            ( VInd n1 args1, VInd n2 args2 ) ->
                if n1 /= n2 || List.length args1 /= List.length args2 then
                    Err (TypeMismatch ("inductive mismatch: " ++ n1 ++ " vs " ++ n2))

                else
                    convertValueList (fuel - 1) env ctx args1 args2

            ( VCtor c1 args1, VCtor c2 args2 ) ->
                if c1 /= c2 || List.length args1 /= List.length args2 then
                    Err (TypeMismatch ("constructor mismatch: " ++ c1 ++ " vs " ++ c2))

                else
                    convertValueListTypedForCtor (fuel - 1) env ctx c1 args1 args2

            ( VNeutral n1, VNeutral n2 ) ->
                convertNeutralFast (fuel - 1) env ctx n1 n2

            _ ->
                Err (TypeMismatch "values are not definitionally equal")


convertNeutralFast : Int -> VerifiedEnv -> Ctx -> Neutral -> Neutral -> Result KernelError ()
convertNeutralFast fuel env ctx n1 n2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case ( n1, n2 ) of
            ( NVar l1, NVar l2 ) ->
                if l1 == l2 then
                    Ok ()

                else
                    Err (TypeMismatch "neutral variable mismatch")

            ( NGlobal g1, NGlobal g2 ) ->
                if g1 == g2 then
                    Ok ()

                else
                    Err (TypeMismatch ("global mismatch: " ++ g1 ++ " vs " ++ g2))

            ( NApp f1 a1, NApp f2 a2 ) ->
                convertNeutralFast (fuel - 1) env ctx f1 f2
                    |> Result.andThen
                        (\() ->
                            case inferNeutral env ctx f1 of
                                Err OutOfFuel ->
                                    Err OutOfFuel

                                Ok fnTy ->
                                    case whnf (fuel - 1) env fnTy of
                                        Err OutOfFuel ->
                                            Err OutOfFuel

                                        Ok ( VPi _ _ dom _, fNext ) ->
                                            convert fNext env ctx dom a1 a2

                                        _ ->
                                            convertNoIrrel (fuel - 1) env ctx a1 a2

                                Err _ ->
                                    convertNoIrrel (fuel - 1) env ctx a1 a2
                        )

            ( NRec r1, NRec r2 ) ->
                if r1.indName /= r2.indName || r1.motiveLevel /= r2.motiveLevel then
                    Err (TypeMismatch "recursor head mismatch")

                else
                    convertNeutralFast (fuel - 1) env ctx r1.major r2.major
                        |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx r1.params r2.params)
                        |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx r1.motive r2.motive)
                        |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx r1.minors r2.minors)
                        |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx r1.indices r2.indices)

            _ ->
                Err (TypeMismatch "neutral mismatch")


convertValueList : Int -> VerifiedEnv -> Ctx -> List Value -> List Value -> Result KernelError ()
convertValueList fuel env ctx xs ys =
    case ( xs, ys ) of
        ( [], [] ) ->
            Ok ()

        ( x :: xr, y :: yr ) ->
            convertNoIrrel fuel env ctx x y
                |> Result.andThen (\() -> convertValueList (fuel - 1) env ctx xr yr)

        _ ->
            Err (TypeMismatch "argument list length mismatch")


convertValueListTypedForCtor : Int -> VerifiedEnv -> Ctx -> String -> List Value -> List Value -> Result KernelError ()
convertValueListTypedForCtor fuel ((VerifiedEnv envData) as env) ctx ctorName args1 args2 =
    case Dict.get ctorName envData.ctors of
        Just ctorInfo ->
            case Dict.get ctorInfo.indName envData.inductives of
                Just checkedInd ->
                    let
                        allBinders =
                            checkedInd.decl.params ++ ctorInfo.ctor.args

                        go f binders xs ys envSoFar =
                            case ( binders, xs, ys ) of
                                ( ( _, _, bTy ) :: restB, x :: xr, y :: yr ) ->
                                    evalWithFuel f env envSoFar bTy
                                        |> Result.andThen
                                            (\( expectedTy, f1 ) ->
                                                convert f1 env ctx expectedTy x y
                                                    |> Result.andThen (\() -> go (f1 - 1) restB xr yr (x :: envSoFar))
                                            )

                                ( [], [], [] ) ->
                                    Ok ()

                                _ ->
                                    convertValueList f env ctx xs ys
                    in
                    go fuel allBinders args1 args2 []

                Nothing ->
                    convertValueList fuel env ctx args1 args2

        Nothing ->
            convertValueList fuel env ctx args1 args2



-- ====== BIDIRECTIONAL TYPE INFERENCE & QTT RELEVANCE ======


infer : VerifiedEnv -> Term -> Result KernelError Value
infer env term =
    inferIn env emptyCtx Computational term


inferIn : VerifiedEnv -> Ctx -> Mode -> Term -> Result KernelError Value
inferIn env ctx mode term =
    case term of
        Var idx ->
            case listGet idx ctx.entries of
                Nothing ->
                    Err (UnboundVar idx)

                Just entry ->
                    if mode == Computational && entry.qty == QZero then
                        Err (ErasedVarUsedInComputational entry.name)

                    else
                        Ok entry.ty

        Global name ->
            inferGlobal env name

        Sort l ->
            case l of
                LProp ->
                    Ok (VSort (LType 0))

                LType n ->
                    if n < 0 then
                        Err (InvalidUniverseLevel n)

                    else
                        Ok (VSort (LType (n + 1)))

        Pi q name dom cod ->
            inferSort env ctx dom
                |> Result.andThen
                    (\u ->
                        eval env ctx.envVals dom
                            |> Result.andThen
                                (\domVal ->
                                    let
                                        nextCtx =
                                            extendCtx name q domVal Nothing ctx
                                    in
                                    inferSort env nextCtx cod
                                        |> Result.map (\v -> VSort (imax u v))
                                )
                    )

        Lam q name ty body ->
            inferSort env ctx ty
                |> Result.andThen
                    (\_ ->
                        eval env ctx.envVals ty
                            |> Result.andThen
                                (\tyVal ->
                                    let
                                        nextCtx =
                                            extendCtx name q tyVal Nothing ctx
                                    in
                                    inferIn env nextCtx mode body
                                        |> Result.andThen
                                            (\bodyTy ->
                                                quote defaultFuel env nextCtx.depth bodyTy
                                                    |> Result.map (\quoted -> VPi q name tyVal (Closure ctx.envVals quoted))
                                            )
                                )
                    )

        App fn arg ->
            inferIn env ctx mode fn
                |> Result.andThen
                    (\fnTy ->
                        whnf defaultFuel env fnTy
                            |> Result.andThen
                                (\( fnTyW, f1 ) ->
                                    case fnTyW of
                                        VPi q _ dom cod ->
                                            isPropType f1 env ctx dom
                                                |> Result.andThen
                                                    (\domIsProp ->
                                                        let
                                                            argMode =
                                                                if q == QZero || domIsProp then
                                                                    Erased

                                                                else
                                                                    mode
                                                        in
                                                        checkIn env ctx argMode arg dom
                                                            |> Result.andThen
                                                                (\() ->
                                                                    eval env ctx.envVals arg
                                                                        |> Result.andThen
                                                                            (\argVal ->
                                                                                evalClosure f1 env cod argVal
                                                                                    |> Result.map Tuple.first
                                                                            )
                                                                )
                                                    )

                                        _ ->
                                            Err (ExpectedPi "function in application does not have Pi type")
                                )
                    )

        Let name ty val body ->
            inferSort env ctx ty
                |> Result.andThen
                    (\_ ->
                        eval env ctx.envVals ty
                            |> Result.andThen
                                (\tyVal ->
                                    isPropType defaultFuel env ctx tyVal
                                        |> Result.andThen
                                            (\tyIsProp ->
                                                let
                                                    valMode =
                                                        if tyIsProp then
                                                            Erased

                                                        else
                                                            mode
                                                in
                                                checkIn env ctx valMode val tyVal
                                                    |> Result.andThen
                                                        (\() ->
                                                            eval env ctx.envVals val
                                                                |> Result.andThen
                                                                    (\v ->
                                                                        let
                                                                            nextCtx =
                                                                                extendCtx name QMany tyVal (Just v) ctx
                                                                        in
                                                                        inferIn env nextCtx mode body
                                                                    )
                                                        )
                                            )
                                )
                    )

        Rec r ->
            inferRec env ctx mode r


checkIn : VerifiedEnv -> Ctx -> Mode -> Term -> Value -> Result KernelError ()
checkIn env ctx mode term expectedTy =
    isPropType defaultFuel env ctx expectedTy
        |> Result.andThen
            (\expIsProp ->
                let
                    effectiveMode =
                        if expIsProp then
                            Erased

                        else
                            mode
                in
                case term of
                    Lam q name ty body ->
                        whnf defaultFuel env expectedTy
                            |> Result.andThen
                                (\( expW, f1 ) ->
                                    case expW of
                                        VPi expQ _ dom cod ->
                                            if q /= expQ then
                                                Err (QuantityMismatch ("lambda binder '" ++ name ++ "' quantity does not match Pi"))

                                            else
                                                inferSort env ctx ty
                                                    |> Result.andThen
                                                        (\_ ->
                                                            eval env ctx.envVals ty
                                                                |> Result.andThen
                                                                    (\tyVal ->
                                                                        convertNoIrrel f1 env ctx tyVal dom
                                                                            |> Result.andThen
                                                                                (\() ->
                                                                                    let
                                                                                        nextCtx =
                                                                                            extendCtx name q dom Nothing ctx
                                                                                    in
                                                                                    evalClosure f1 env cod (VNeutral (NVar ctx.depth))
                                                                                        |> Result.andThen (\( codVal, _ ) -> checkIn env nextCtx effectiveMode body codVal)
                                                                                )
                                                                    )
                                                        )

                                        _ ->
                                            Err (ExpectedPi "checking lambda against non-Pi type")
                                )

                    _ ->
                        inferIn env ctx effectiveMode term
                            |> Result.andThen (\actualTy -> convertNoIrrel defaultFuel env ctx actualTy expectedTy)
            )


inferSort : VerifiedEnv -> Ctx -> Term -> Result KernelError Level
inferSort env ctx term =
    inferIn env ctx Erased term
        |> Result.andThen
            (\ty ->
                whnf defaultFuel env ty
                    |> Result.andThen
                        (\( tyW, _ ) ->
                            case tyW of
                                VSort l ->
                                    Ok l

                                _ ->
                                    Err (ExpectedSort "type expression does not have a Sort type")
                        )
            )


inferGlobal : VerifiedEnv -> String -> Result KernelError Value
inferGlobal ((VerifiedEnv envData) as env) name =
    case Dict.get name envData.defs of
        Just def ->
            eval env [] def.ty

        Nothing ->
            case Dict.get name envData.theorems of
                Just thmTy ->
                    eval env [] thmTy

                Nothing ->
                    case Dict.get name envData.inductives of
                        Just checkedInd ->
                            eval env [] (inductiveTypeTerm checkedInd.decl)

                        Nothing ->
                            case Dict.get name envData.ctors of
                                Just ctorInfo ->
                                    case Dict.get ctorInfo.indName envData.inductives of
                                        Just checkedInd ->
                                            eval env [] (ctorTypeTerm checkedInd.decl ctorInfo.ctor)

                                        Nothing ->
                                            Err (UnknownGlobal ctorInfo.indName)

                                Nothing ->
                                    Err (UnknownGlobal name)


inferNeutral : VerifiedEnv -> Ctx -> Neutral -> Result KernelError Value
inferNeutral env ctx neu =
    case neu of
        NVar lvl ->
            let
                idx =
                    ctx.depth - lvl - 1
            in
            case listGet idx ctx.entries of
                Just entry ->
                    Ok entry.ty

                Nothing ->
                    Err (UnboundVar idx)

        NGlobal name ->
            inferGlobal env name

        NApp fn arg ->
            inferNeutral env ctx fn
                |> Result.andThen
                    (\fnTy ->
                        whnf defaultFuel env fnTy
                            |> Result.andThen
                                (\( fnTyW, f1 ) ->
                                    case fnTyW of
                                        VPi _ _ _ cod ->
                                            evalClosure f1 env cod arg |> Result.map Tuple.first

                                        _ ->
                                            Err (ExpectedPi "neutral application on non-Pi")
                                )
                    )

        NRec r ->
            vAppMany defaultFuel env r.motive (r.indices ++ [ VNeutral r.major ]) |> Result.map Tuple.first


inferRec : VerifiedEnv -> Ctx -> Mode -> RecApp -> Result KernelError Value
inferRec ((VerifiedEnv envData) as env) ctx mode r =
    case Dict.get r.indName envData.inductives of
        Nothing ->
            Err (UnknownGlobal r.indName)

        Just checkedInd ->
            let
                ind =
                    checkedInd.decl
            in
            if ind.resultLevel == LProp && r.motiveLevel /= LProp && not checkedInd.allowLargeElim then
                Err (LargeEliminationForbidden ind.name)

            else if List.length r.params /= List.length ind.params then
                Err (InvalidRecursorArity (ind.name ++ ".rec expects " ++ String.fromInt (List.length ind.params) ++ " params"))

            else if List.length r.minors /= List.length ind.ctors then
                Err (InvalidRecursorArity (ind.name ++ ".rec expects " ++ String.fromInt (List.length ind.ctors) ++ " minor branches"))

            else if List.length r.indices /= List.length ind.indices then
                Err (InvalidRecursorArity (ind.name ++ ".rec expects " ++ String.fromInt (List.length ind.indices) ++ " indices"))

            else
                checkTelescope env ctx Erased ind.params r.params []
                    |> Result.andThen
                        (\paramValsRev ->
                            let
                                paramVals =
                                    List.reverse paramValsRev

                                motiveTyTerm =
                                    buildMotiveType ind checkedInd.erasedMajor r.motiveLevel
                            in
                            eval env paramValsRev motiveTyTerm
                                |> Result.andThen
                                    (\motiveTyVal ->
                                        checkIn env ctx Erased r.motive motiveTyVal
                                            |> Result.andThen
                                                (\() ->
                                                    eval env ctx.envVals r.motive
                                                        |> Result.andThen
                                                            (\motiveVal ->
                                                                let
                                                                    minorMode =
                                                                        if r.motiveLevel == LProp then
                                                                            Erased

                                                                        else
                                                                            mode
                                                                in
                                                                checkMinors env ctx minorMode ind paramValsRev motiveVal ind.ctors r.minors
                                                                    |> Result.andThen
                                                                        (\() ->
                                                                            checkTelescope env ctx Erased ind.indices r.indices paramValsRev
                                                                                |> Result.andThen
                                                                                    (\idxAndParamValsRev ->
                                                                                        let
                                                                                            indexVals =
                                                                                                List.reverse (List.take (List.length ind.indices) idxAndParamValsRev)

                                                                                            majorExpectedTy =
                                                                                                VInd ind.name (paramVals ++ indexVals)

                                                                                            majorMode =
                                                                                                if checkedInd.erasedMajor || r.motiveLevel == LProp then
                                                                                                    Erased

                                                                                                else
                                                                                                    mode
                                                                                        in
                                                                                        checkIn env ctx majorMode r.major majorExpectedTy
                                                                                            |> Result.andThen
                                                                                                (\() ->
                                                                                                    eval env ctx.envVals r.major
                                                                                                        |> Result.andThen
                                                                                                            (\majorVal ->
                                                                                                                vAppMany defaultFuel env motiveVal (indexVals ++ [ majorVal ])
                                                                                                                    |> Result.map Tuple.first
                                                                                                            )
                                                                                                )
                                                                                    )
                                                                        )
                                                            )
                                                )
                                    )
                        )


checkTelescope :
    VerifiedEnv
    -> Ctx
    -> Mode
    -> List ( Quantity, String, Term )
    -> List Term
    -> List Value
    -> Result KernelError (List Value)
checkTelescope env ctx mode binders terms envSoFar =
    case ( binders, terms ) of
        ( [], [] ) ->
            Ok envSoFar

        ( ( q, _, bTy ) :: restB, t :: restT ) ->
            eval env envSoFar bTy
                |> Result.andThen
                    (\expectedTy ->
                        let
                            tMode =
                                if q == QZero then
                                    Erased

                                else
                                    mode
                        in
                        checkIn env ctx tMode t expectedTy
                            |> Result.andThen
                                (\() ->
                                    eval env ctx.envVals t
                                        |> Result.andThen (\v -> checkTelescope env ctx mode restB restT (v :: envSoFar))
                                )
                    )

        _ ->
            Err (InvalidRecursorArity "telescope length mismatch")


buildMotiveType : IndDecl -> Bool -> Level -> Term
buildMotiveType ind erasedMajor motiveLevel =
    let
        numParams =
            List.length ind.params

        numIndices =
            List.length ind.indices

        paramVars =
            List.range 0 (numParams - 1)
                |> List.map (\k -> Var (numIndices + numParams - 1 - k))

        indexVars =
            List.range 0 (numIndices - 1)
                |> List.map (\k -> Var (numIndices - 1 - k))

        majorTy =
            List.foldl (\a f -> App f a) (Global ind.name) (paramVars ++ indexVars)

        majorQty =
            if erasedMajor then
                QZero

            else
                QMany

        inner =
            Pi majorQty "_major" majorTy (Sort motiveLevel)
    in
    wrapPis ind.indices inner


checkMinors :
    VerifiedEnv
    -> Ctx
    -> Mode
    -> IndDecl
    -> List Value
    -> Value
    -> List CtorDecl
    -> List Term
    -> Result KernelError ()
checkMinors env ctx mode ind paramValsRev motiveVal ctors minors =
    case ( ctors, minors ) of
        ( [], [] ) ->
            Ok ()

        ( ctor :: restC, minor :: restM ) ->
            let
                minorTyTerm =
                    buildMinorType ind ctor
            in
            eval env (motiveVal :: paramValsRev) minorTyTerm
                |> Result.andThen
                    (\minorTyVal ->
                        checkIn env ctx mode minor minorTyVal
                            |> Result.andThen (\() -> checkMinors env ctx mode ind paramValsRev motiveVal restC restM)
                    )

        _ ->
            Err (InvalidRecursorArity "minor branch count mismatch")


{-| Builds the minor premise type for `ctor`, preserving each recursive field's
quantity `q` on its corresponding IH binder (so `QZero` fields produce `QZero` IHs).
-}
buildMinorType : IndDecl -> CtorDecl -> Term
buildMinorType ind ctor =
    let
        numParams =
            List.length ind.params

        numArgs =
            List.length ctor.args

        shiftedArgs =
            List.indexedMap
                (\j ( q, name, argTy ) ->
                    ( q, name, shiftAbove j 1 argTy )
                )
                ctor.args

        recFields =
            List.indexedMap
                (\j ( q, _, argTy ) ->
                    case isDirectRecArgWithParams ind argTy of
                        Just idxTerms ->
                            Just ( j, q, List.map (shiftAbove j 1) idxTerms )

                        Nothing ->
                            Nothing
                )
                ctor.args
                |> List.filterMap identity

        numIHs =
            List.length recFields

        motiveVarAtEnd =
            Var (numIHs + numArgs)

        paramVarsAtEnd =
            List.range 0 (numParams - 1)
                |> List.map (\k -> Var (numIHs + numArgs + 1 + (numParams - 1 - k)))

        argVarsAtEnd =
            List.range 0 (numArgs - 1)
                |> List.map (\j -> Var (numIHs + (numArgs - 1 - j)))

        ctorAppAtEnd =
            List.foldl (\a f -> App f a) (Global ctor.name) (paramVarsAtEnd ++ argVarsAtEnd)

        ctorIndexArgsAtEnd =
            List.map (\t -> shiftAbove 0 numIHs (shiftAbove numArgs 1 t)) ctor.indexArgs

        retTerm =
            List.foldl (\a f -> App f a) motiveVarAtEnd (ctorIndexArgsAtEnd ++ [ ctorAppAtEnd ])

        ihBinders =
            List.indexedMap
                (\ihIdx ( fieldIdx, fieldQty, recIdxTerms ) ->
                    let
                        motiveVar =
                            Var (ihIdx + numArgs)

                        fieldVar =
                            Var (ihIdx + (numArgs - 1 - fieldIdx))

                        idxShift =
                            (numArgs - fieldIdx) + ihIdx

                        recIdxsHere =
                            List.map (shiftAbove 0 idxShift) recIdxTerms

                        ihTy =
                            List.foldl (\a f -> App f a) motiveVar (recIdxsHere ++ [ fieldVar ])
                    in
                    ( fieldQty, "_ih_" ++ String.fromInt ihIdx, ihTy )
                )
                recFields
    in
    wrapPis shiftedArgs (wrapPis ihBinders retTerm)



-- ====== DECLARATION CHECKERS (THE ONLY WAY TO EXTEND VerifiedEnv) ======


checkInductive : VerifiedEnv -> IndDecl -> Result KernelError VerifiedEnv
checkInductive env decl =
    checkInductiveInternal False False env decl


checkInductiveInternal : Bool -> Bool -> VerifiedEnv -> IndDecl -> Result KernelError VerifiedEnv
checkInductiveInternal allowLarge erasedMajor ((VerifiedEnv envData) as env) decl =
    if hasGlobal decl.name env then
        Err (DuplicateGlobal decl.name)

    else
        checkInductiveHeader env decl
            |> Result.andThen
                (\( ctxAfterParams, _ ) ->
                    let
                        provisionalInd =
                            { decl = decl
                            , allowLargeElim = allowLarge
                            , erasedMajor = erasedMajor
                            , paramStrictlyPositive = List.map (\_ -> True) decl.params
                            }

                        envWithInd =
                            VerifiedEnv { envData | inductives = Dict.insert decl.name provisionalInd envData.inductives }
                    in
                    checkConstructors envWithInd ctxAfterParams decl decl.ctors Set.empty
                        |> Result.map
                            (\() ->
                                let
                                    posParams =
                                        computeParamPositivity envWithInd decl

                                    finalInd =
                                        { provisionalInd | paramStrictlyPositive = posParams }

                                    newCtors =
                                        List.indexedMap
                                            (\idx c ->
                                                ( c.name, { indName = decl.name, ctorIndex = idx, ctor = c } )
                                            )
                                            decl.ctors
                                            |> List.foldl (\( k, v ) d -> Dict.insert k v d) envData.ctors
                                in
                                VerifiedEnv
                                    { envData
                                        | inductives = Dict.insert decl.name finalInd envData.inductives
                                        , ctors = newCtors
                                    }
                            )
                )


checkInductiveHeader : VerifiedEnv -> IndDecl -> Result KernelError ( Ctx, Ctx )
checkInductiveHeader env decl =
    let
        checkTele binders ctx =
            case binders of
                [] ->
                    Ok ctx

                ( q, name, ty ) :: rest ->
                    inferSort env ctx ty
                        |> Result.andThen
                            (\_ ->
                                eval env ctx.envVals ty
                                    |> Result.andThen (\tyVal -> checkTele rest (extendCtx name q tyVal Nothing ctx))
                            )
    in
    checkTele decl.params emptyCtx
        |> Result.andThen
            (\ctxParams ->
                checkTele decl.indices ctxParams
                    |> Result.map (\ctxAll -> ( ctxParams, ctxAll ))
            )


checkConstructors :
    VerifiedEnv
    -> Ctx
    -> IndDecl
    -> List CtorDecl
    -> Set String
    -> Result KernelError ()
checkConstructors env ctxParams decl ctors seen =
    case ctors of
        [] ->
            Ok ()

        ctor :: rest ->
            if hasGlobal ctor.name env || Set.member ctor.name seen then
                Err (DuplicateGlobal ctor.name)

            else
                checkOneCtor env ctxParams decl ctor
                    |> Result.andThen (\() -> checkConstructors env ctxParams decl rest (Set.insert ctor.name seen))


checkOneCtor : VerifiedEnv -> Ctx -> IndDecl -> CtorDecl -> Result KernelError ()
checkOneCtor env ctxParams decl ctor =
    let
        numParams =
            List.length decl.params

        numIndices =
            List.length decl.indices

        checkArgs args argIdx ctx =
            case args of
                [] ->
                    Ok ctx

                ( q, name, argTy ) :: rest ->
                    inferSort env ctx argTy
                        |> Result.andThen
                            (\argLevel ->
                                if decl.resultLevel /= LProp && not (levelLeq argLevel decl.resultLevel) then
                                    Err (ConstructorUniverseTooLarge decl.name ctor.name)

                                else
                                    case checkStrictPositivityAndUniformity env decl.name numParams numIndices argIdx argTy of
                                        Err err ->
                                            Err (err decl.name ctor.name)

                                        Ok () ->
                                            eval env ctx.envVals argTy
                                                |> Result.andThen
                                                    (\tyVal ->
                                                        checkArgs rest (argIdx + 1) (extendCtx name q tyVal Nothing ctx)
                                                    )
                            )
    in
    checkArgs ctor.args 0 ctxParams
        |> Result.andThen
            (\ctxAfterArgs ->
                if List.length ctor.indexArgs /= numIndices then
                    Err (InvalidRecursorArity ("constructor '" ++ ctor.name ++ "' index count mismatch"))

                else if List.any (occursFreeGlobal decl.name) ctor.indexArgs then
                    Err (NonPositiveOccurrence decl.name ctor.name)

                else
                    checkTelescope env ctxAfterArgs Erased decl.indices ctor.indexArgs ctxParams.envVals
                        |> Result.map (\_ -> ())
            )


{-| Checks BOTH strict positivity AND uniform recursive parameters at every
occurrence of `indName` inside `ty` (tracking binder depth above `params`).
-}
checkStrictPositivityAndUniformity :
    VerifiedEnv
    -> String
    -> Int
    -> Int
    -> Int
    -> Term
    -> Result (String -> String -> KernelError) ()
checkStrictPositivityAndUniformity ((VerifiedEnv envData) as env) indName numParams numIndices depth ty =
    case ty of
        Pi _ _ dom cod ->
            if occursFreeGlobal indName dom then
                Err NonPositiveOccurrence

            else
                checkStrictPositivityAndUniformity env indName numParams numIndices (depth + 1) cod

        _ ->
            let
                ( head, args ) =
                    unrollApp ty
            in
            case head of
                Global g ->
                    if g == indName then
                        let
                            expectedParamVars =
                                List.range 0 (numParams - 1)
                                    |> List.map (\k -> Var (depth + numParams - 1 - k))
                        in
                        if List.any (occursFreeGlobal indName) args then
                            Err NonPositiveOccurrence

                        else if List.length args /= numParams + numIndices then
                            Err NonUniformRecursiveParam

                        else if List.take numParams args /= expectedParamVars then
                            Err NonUniformRecursiveParam

                        else
                            Ok ()

                    else
                        case Dict.get g envData.inductives of
                            Just otherInd ->
                                checkArgsWithPositivityUniform env indName numParams numIndices depth otherInd.paramStrictlyPositive args

                            Nothing ->
                                if List.any (occursFreeGlobal indName) args then
                                    Err NonPositiveOccurrence

                                else
                                    Ok ()

                _ ->
                    if occursFreeGlobal indName ty then
                        Err NonPositiveOccurrence

                    else
                        Ok ()


checkArgsWithPositivityUniform :
    VerifiedEnv
    -> String
    -> Int
    -> Int
    -> Int
    -> List Bool
    -> List Term
    -> Result (String -> String -> KernelError) ()
checkArgsWithPositivityUniform env indName numParams numIndices depth posFlags args =
    case ( posFlags, args ) of
        ( True :: restFlags, a :: restArgs ) ->
            checkStrictPositivityAndUniformity env indName numParams numIndices depth a
                |> Result.andThen (\() -> checkArgsWithPositivityUniform env indName numParams numIndices depth restFlags restArgs)

        ( False :: restFlags, a :: restArgs ) ->
            if occursFreeGlobal indName a then
                Err NonPositiveOccurrence

            else
                checkArgsWithPositivityUniform env indName numParams numIndices depth restFlags restArgs

        ( [], restArgs ) ->
            -- Trailing arguments are indices of `Other`: NEVER positive!
            if List.any (occursFreeGlobal indName) restArgs then
                Err NonPositiveOccurrence

            else
                Ok ()

        ( _, [] ) ->
            Ok ()


{-| Computes whether each parameter `k` of `decl` is strictly positive across:
  1. ALL `ctor.args` (strictly positive),
  2. ALL `decl.indices` (must NOT occur at all — indices are invariant!),
  3. ALL `ctor.indexArgs` (must NOT occur at all — index equations are invariant!).
-}
computeParamPositivity : VerifiedEnv -> IndDecl -> List Bool
computeParamPositivity env decl =
    let
        numParams =
            List.length decl.params

        checkParam k =
            let
                indicesOk =
                    List.indexedMap
                        (\idxPos ( _, _, idxTy ) ->
                            not (occursVar (idxPos + (numParams - 1 - k)) idxTy)
                        )
                        decl.indices
                        |> List.all identity

                ctorsOk =
                    List.all
                        (\ctor ->
                            let
                                numArgs =
                                    List.length ctor.args

                                argsOk =
                                    List.indexedMap
                                        (\argIdx ( _, _, argTy ) ->
                                            isVarStrictlyPositive env (argIdx + (numParams - 1 - k)) argTy
                                        )
                                        ctor.args
                                        |> List.all identity

                                idxArgsOk =
                                    List.all (\t -> not (occursVar (numArgs + (numParams - 1 - k)) t)) ctor.indexArgs
                            in
                            argsOk && idxArgsOk
                        )
                        decl.ctors
            in
            indicesOk && ctorsOk
    in
    List.range 0 (numParams - 1) |> List.map checkParam


isVarStrictlyPositive : VerifiedEnv -> Int -> Term -> Bool
isVarStrictlyPositive ((VerifiedEnv envData) as env) targetIdx ty =
    case ty of
        Pi _ _ dom cod ->
            not (occursVar targetIdx dom) && isVarStrictlyPositive env (targetIdx + 1) cod

        _ ->
            let
                ( head, args ) =
                    unrollApp ty
            in
            case head of
                Var i ->
                    if i == targetIdx then
                        List.isEmpty args

                    else
                        List.all (\a -> not (occursVar targetIdx a)) args

                Global g ->
                    case Dict.get g envData.inductives of
                        Just otherInd ->
                            checkVarArgsPositivity env targetIdx otherInd.paramStrictlyPositive args

                        Nothing ->
                            List.all (\a -> not (occursVar targetIdx a)) args

                _ ->
                    not (occursVar targetIdx ty)


checkVarArgsPositivity : VerifiedEnv -> Int -> List Bool -> List Term -> Bool
checkVarArgsPositivity env targetIdx posFlags args =
    case ( posFlags, args ) of
        ( True :: restFlags, a :: restArgs ) ->
            isVarStrictlyPositive env targetIdx a && checkVarArgsPositivity env targetIdx restFlags restArgs

        ( False :: restFlags, a :: restArgs ) ->
            not (occursVar targetIdx a) && checkVarArgsPositivity env targetIdx restFlags restArgs

        ( [], restArgs ) ->
            -- Trailing arguments are indices of `Other`: NEVER positive!
            List.all (\a -> not (occursVar targetIdx a)) restArgs

        ( _, [] ) ->
            True


checkDef : VerifiedEnv -> DefDecl -> Result KernelError VerifiedEnv
checkDef ((VerifiedEnv envData) as env) def =
    if hasGlobal def.name env then
        Err (DuplicateGlobal def.name)

    else
        inferSort env emptyCtx def.ty
            |> Result.andThen
                (\_ ->
                    eval env [] def.ty
                        |> Result.andThen
                            (\tyVal ->
                                checkIn env emptyCtx Computational def.body tyVal
                                    |> Result.map
                                        (\() ->
                                            VerifiedEnv { envData | defs = Dict.insert def.name def envData.defs }
                                        )
                            )
                )


checkTheorem : VerifiedEnv -> String -> Term -> Term -> Result KernelError VerifiedEnv
checkTheorem ((VerifiedEnv envData) as env) name thmTy proof =
    if hasGlobal name env then
        Err (DuplicateGlobal name)

    else
        inferSort env emptyCtx thmTy
            |> Result.andThen
                (\lvl ->
                    if lvl /= LProp then
                        Err (TheoremMustBeProp name)

                    else
                        eval env [] thmTy
                            |> Result.andThen
                                (\tyVal ->
                                    checkIn env emptyCtx Erased proof tyVal
                                        |> Result.map
                                            (\() ->
                                                VerifiedEnv { envData | theorems = Dict.insert name thmTy envData.theorems }
                                            )
                                )
                )



-- ====== QUOTATION & DE BRUIJN UTILITIES ======


quote : Int -> VerifiedEnv -> Int -> Value -> Result KernelError Term
quote fuel env depth val =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case val of
            VSort l ->
                Ok (Sort l)

            VPi q name dom cod ->
                quote (fuel - 1) env depth dom
                    |> Result.andThen
                        (\qDom ->
                            evalClosure (fuel - 1) env cod (VNeutral (NVar depth))
                                |> Result.andThen
                                    (\( cVal, f1 ) ->
                                        quote f1 env (depth + 1) cVal
                                            |> Result.map (\qCod -> Pi q name qDom qCod)
                                    )
                        )

            VLam q name ty cl ->
                quote (fuel - 1) env depth ty
                    |> Result.andThen
                        (\qTy ->
                            evalClosure (fuel - 1) env cl (VNeutral (NVar depth))
                                |> Result.andThen
                                    (\( bVal, f1 ) ->
                                        quote f1 env (depth + 1) bVal
                                            |> Result.map (\qBody -> Lam q name qTy qBody)
                                    )
                        )

            VInd name args ->
                quoteList (fuel - 1) env depth args
                    |> Result.map (\qArgs -> List.foldl (\a f -> App f a) (Global name) qArgs)

            VCtor name args ->
                quoteList (fuel - 1) env depth args
                    |> Result.map (\qArgs -> List.foldl (\a f -> App f a) (Global name) qArgs)

            VNeutral neu ->
                quoteNeutral (fuel - 1) env depth neu


quoteList : Int -> VerifiedEnv -> Int -> List Value -> Result KernelError (List Term)
quoteList fuel env depth vals =
    let
        go vs acc =
            case vs of
                [] ->
                    Ok (List.reverse acc)

                v :: rest ->
                    quote fuel env depth v
                        |> Result.andThen (\qt -> go rest (qt :: acc))
    in
    go vals []


quoteNeutral : Int -> VerifiedEnv -> Int -> Neutral -> Result KernelError Term
quoteNeutral fuel env depth neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case neu of
            NVar lvl ->
                Ok (Var (depth - lvl - 1))

            NGlobal name ->
                Ok (Global name)

            NApp fn arg ->
                Result.map2 App
                    (quoteNeutral (fuel - 1) env depth fn)
                    (quote (fuel - 1) env depth arg)

            NRec r ->
                quoteList (fuel - 1) env depth r.params
                    |> Result.andThen
                        (\qParams ->
                            quote (fuel - 1) env depth r.motive
                                |> Result.andThen
                                    (\qMotive ->
                                        quoteList (fuel - 1) env depth r.minors
                                            |> Result.andThen
                                                (\qMinors ->
                                                    quoteList (fuel - 1) env depth r.indices
                                                        |> Result.andThen
                                                            (\qIndices ->
                                                                quoteNeutral (fuel - 1) env depth r.major
                                                                    |> Result.map
                                                                        (\qMajor ->
                                                                            Rec
                                                                                { indName = r.indName
                                                                                , motiveLevel = r.motiveLevel
                                                                                , params = qParams
                                                                                , motive = qMotive
                                                                                , minors = qMinors
                                                                                , indices = qIndices
                                                                                , major = qMajor
                                                                                }
                                                                        )
                                                            )
                                                )
                                    )
                        )


inductiveTypeTerm : IndDecl -> Term
inductiveTypeTerm ind =
    wrapPis ind.params (wrapPis ind.indices (Sort ind.resultLevel))


ctorTypeTerm : IndDecl -> CtorDecl -> Term
ctorTypeTerm ind ctor =
    let
        numParams =
            List.length ind.params

        numArgs =
            List.length ctor.args

        paramVars =
            List.range 0 (numParams - 1)
                |> List.map (\k -> Var (numArgs + numParams - 1 - k))

        ret =
            List.foldl (\a f -> App f a) (Global ind.name) (paramVars ++ ctor.indexArgs)
    in
    wrapPis ind.params (wrapPis ctor.args ret)


wrapPis : List ( Quantity, String, Term ) -> Term -> Term
wrapPis binders body =
    List.foldr (\( q, name, ty ) acc -> Pi q name ty acc) body binders


shiftAbove : Int -> Int -> Term -> Term
shiftAbove cutoff delta term =
    if delta == 0 then
        term

    else
        case term of
            Var i ->
                if i >= cutoff then
                    Var (i + delta)

                else
                    Var i

            Global g ->
                Global g

            Sort l ->
                Sort l

            Pi q n dom cod ->
                Pi q n (shiftAbove cutoff delta dom) (shiftAbove (cutoff + 1) delta cod)

            Lam q n ty body ->
                Lam q n (shiftAbove cutoff delta ty) (shiftAbove (cutoff + 1) delta body)

            App f a ->
                App (shiftAbove cutoff delta f) (shiftAbove cutoff delta a)

            Let n ty val body ->
                Let n (shiftAbove cutoff delta ty) (shiftAbove cutoff delta val) (shiftAbove (cutoff + 1) delta body)

            Rec r ->
                Rec
                    { indName = r.indName
                    , motiveLevel = r.motiveLevel
                    , params = List.map (shiftAbove cutoff delta) r.params
                    , motive = shiftAbove cutoff delta r.motive
                    , minors = List.map (shiftAbove cutoff delta) r.minors
                    , indices = List.map (shiftAbove cutoff delta) r.indices
                    , major = shiftAbove cutoff delta r.major
                    }


occursFreeGlobal : String -> Term -> Bool
occursFreeGlobal name term =
    case term of
        Var _ ->
            False

        Global g ->
            g == name

        Sort _ ->
            False

        Pi _ _ dom cod ->
            occursFreeGlobal name dom || occursFreeGlobal name cod

        Lam _ _ ty body ->
            occursFreeGlobal name ty || occursFreeGlobal name body

        App f a ->
            occursFreeGlobal name f || occursFreeGlobal name a

        Let _ ty val body ->
            occursFreeGlobal name ty || occursFreeGlobal name val || occursFreeGlobal name body

        Rec r ->
            r.indName == name
                || List.any (occursFreeGlobal name) r.params
                || occursFreeGlobal name r.motive
                || List.any (occursFreeGlobal name) r.minors
                || List.any (occursFreeGlobal name) r.indices
                || occursFreeGlobal name r.major


occursVar : Int -> Term -> Bool
occursVar target term =
    case term of
        Var i ->
            i == target

        Global _ ->
            False

        Sort _ ->
            False

        Pi _ _ dom cod ->
            occursVar target dom || occursVar (target + 1) cod

        Lam _ _ ty body ->
            occursVar target ty || occursVar (target + 1) body

        App f a ->
            occursVar target f || occursVar target a

        Let _ ty val body ->
            occursVar target ty || occursVar target val || occursVar (target + 1) body

        Rec r ->
            List.any (occursVar target) r.params
                || occursVar target r.motive
                || List.any (occursVar target) r.minors
                || List.any (occursVar target) r.indices
                || occursVar target r.major


listGet : Int -> List a -> Maybe a
listGet idx xs =
    if idx < 0 then
        Nothing

    else
        case ( idx, xs ) of
            ( 0, x :: _ ) ->
                Just x

            ( n, _ :: rest ) ->
                listGet (n - 1) rest

            _ ->
                Nothing
