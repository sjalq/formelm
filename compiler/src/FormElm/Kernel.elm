module FormElm.Kernel exposing
    ( Value(..)
    , Closure(..)
    , Neutral(..)
    , IndDecl
    , CtorDecl
    , DefDecl
    , OpaqueDecl
    , VerifiedEnv
    , Declaration(..)
    , declarations
    , KernelError(..)
    , emptyEnv
    , initEnv
    , usesQuotient
    , checkInductive
    , checkInductives
    , inductiveGroup
    , mentionsFamily
    , checkOpaqueType
    , checkDef
    , checkRecursive
    , checkBody
    , checkFactInCtx
    , checkTheorem
    , checkJointTheorems
    , lookupInd
    , recursorMotive
    , buildMinorType
    , isDirectRecArgWithParams
    , unrollApp
    , parameterPositivity
    , lookupOpaque
    , lookupCtor
    , lookupDef
    , listTheorems
    , lookupTheorem
    , levelTemplate
    , listDefs
    , eval
    , whnf
    , convert
    , convertInCtx
    , compareInCtx
    , sortInCtx
    , normalizeInCtx
    , simplifyInCtx
    , exposeInCtx
    , occursVar
    , defaultFuel
    , withProofFuel
    , infer
    , errorToString
    , imax
    , levelSucc
    , sortOfLevel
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
import FormElm.CoreRules as Rules exposing (Usage(..), usageSet)
import FormElm.Kernel.Scheme as Scheme
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), RecApp, Term(..), listGet, mapChildren, shiftAbove, substitute)
import FormElm.Kernel.Termination as Termination
import FormElm.Sort as Sorts
import Set exposing (Set)



-- ====== SEMANTIC VALUES (DE BRUIJN LEVELS, EXPLICIT CLOSURES) ======


type Value
    = VSort Level
    | VPi Quantity String Value Closure
    | VLam Quantity String Value Closure
    | VCtor String (List Value)
    | VInd String (List Value)
    | VQuotType Value Value
    | VQuotMk Value Value Value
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
    | NQuotLift
        { a : Value
        , r : Value
        , b : Value
        , f : Value
        , h : Value
        , q : Neutral
        }
    | NQuotSound
        { a : Value
        , r : Value
        , x : Value
        , y : Value
        , rxy : Value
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


{-| Abstract opaque type family (e.g. `Cmd`, `Sub`, `Program`, `Html`) with
NO constructors and NO recursor. Unlike `Empty`, opaque types cannot be
eliminated into `Empty` or anything else.
-}
type alias OpaqueDecl =
    { name : String
    , params : List ( Quantity, String, Term )
    , resultLevel : Level
    }


type alias CheckedInd =
    { decl : IndDecl
    , group : List String
    , allowLargeElim : Bool
    , erasedMajor : Bool
    , isRecursive : Bool
    , paramStrictlyPositive : List Bool
    }


type alias CtorInfo =
    { indName : String
    , ctorIndex : Int
    , ctor : CtorDecl
    }


{-| A declaration retained in dependency order for replay. Constructing a
Declaration cannot extend a VerifiedEnv. Only successful checks record one.
-}
type Declaration
    = Inductive IndDecl
    | Mutual (List String) IndDecl
    | Opaque OpaqueDecl
    | Definition DefDecl
    | RecursiveDefinition (List ( String, List Int )) DefDecl
    | Theorem String Term Term
    | JointTheorem (List ( String, List Int )) String Term Term


type VerifiedEnv
    = VerifiedEnv
        { proofFuel : Int
        , inductives : Dict String CheckedInd
        , opaques : Dict String OpaqueDecl
        , ctors : Dict String CtorInfo
        , defs : Dict String DefDecl
        , bounds : Scheme.Bounds
        , guards : Dict String (List Int)
        , theorems : Dict String Term
        , quotientUsers : Set String
        , history : List Declaration
        }


declarations : VerifiedEnv -> List Declaration
declarations (VerifiedEnv data) =
    List.reverse data.history


usesQuotient : VerifiedEnv -> Bool
usesQuotient (VerifiedEnv envData) =
    not (Set.isEmpty envData.quotientUsers)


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
    , entries = Rules.ctxExtend { name = name, qty = qty, ty = ty, defVal = maybeVal } ctx.entries
    , envVals = Rules.ctxExtend v ctx.envVals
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
    | LinearVarNotUsed String
    | LinearVarUsedMultipleTimes String
    | LinearVarPassedToUnrestricted String
    | LinearUsageMismatchAcrossBranches
    | LinearCapturedInRecursiveMinor
    | LinearRecursiveField String String
    | NonPositiveOccurrence String String
    | NonUniformRecursiveParam String String
    | ConstructorUniverseTooLarge String String
    | LargeEliminationForbidden String
    | InvalidRecursorArity String
    | InvalidDescent String
    | TheoremMustBeProp String
    | OutOfFuel


errorToString : KernelError -> String
errorToString err =
    case err of
        DuplicateGlobal name ->
            "KernelError: duplicate global '" ++ name ++ "'"

        UnknownGlobal name ->
            case Sorts.instance name of
                Just requested ->
                    "KernelError: " ++ requested.member ++ " needs a higher universe for its parameters. Each parameter must itself have a sort."

                Nothing ->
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

        LinearVarNotUsed name ->
            "KernelError: linear (1-quantity) variable '" ++ name ++ "' was not consumed"

        LinearVarUsedMultipleTimes name ->
            "KernelError: linear (1-quantity) variable '" ++ name ++ "' used more than once"

        LinearVarPassedToUnrestricted name ->
            "KernelError: linear (1-quantity) variable '" ++ name ++ "' passed to unrestricted parameter"

        LinearUsageMismatchAcrossBranches ->
            "KernelError: linear (1-quantity) variables must be consumed identically across all case branches"

        LinearCapturedInRecursiveMinor ->
            "KernelError: linear (1-quantity) variables cannot be captured inside a recursive eliminator branch"

        LinearRecursiveField indName ctorName ->
            "KernelError: recursive field in constructor '" ++ ctorName ++ "' of '" ++ indName ++ "' cannot have linear (1) quantity"

        NonPositiveOccurrence indName ctorName ->
            "KernelError: non-strictly-positive occurrence of '" ++ indName ++ "' in constructor '" ++ ctorName ++ "'"

        NonUniformRecursiveParam indName ctorName ->
            "KernelError: nonuniform recursive parameter for '" ++ indName ++ "' in constructor '" ++ ctorName ++ "'"

        ConstructorUniverseTooLarge indName ctorName ->
            "KernelError: constructor '" ++ ctorName ++ "' of '" ++ indName ++ "' has a field in a universe larger than the inductive"

        LargeEliminationForbidden indName ->
            "KernelError: large elimination from Prop inductive '" ++ indName ++ "' into Type is forbidden"

        InvalidDescent msg ->
            "KernelError: non-structural recursion. " ++ msg

        InvalidRecursorArity msg ->
            "KernelError: invalid recursor application: " ++ msg

        TheoremMustBeProp name ->
            "KernelError: theorem '" ++ name ++ "' must have a type in Prop"

        OutOfFuel ->
            "KernelError: reduction fuel exhausted during conversion"



-- ====== UNIVERSE ARITHMETIC ======


validateLevel : Level -> Result KernelError Level
validateLevel level =
    if Sorts.valid level then
        Ok level

    else
        case level of
            LType n ->
                Err (InvalidUniverseLevel n)

            _ ->
                Err (ExpectedSort "non-canonical or out-of-range symbolic universe")


toRuleQty : Quantity -> Rules.Qty
toRuleQty q =
    case q of
        QZero ->
            Rules.Q0

        QOne ->
            Rules.Q1

        QMany ->
            Rules.QOmega


toRuleMode : Mode -> Rules.CheckMode
toRuleMode m =
    case m of
        Computational ->
            Rules.CompMode

        Erased ->
            Rules.ErasedMode


fromRuleMode : Rules.CheckMode -> Mode
fromRuleMode m =
    case m of
        Rules.CompMode ->
            Computational

        Rules.ErasedMode ->
            Erased


imax : Level -> Level -> Level
imax =
    Sorts.product


levelSucc : Level -> Level
levelSucc =
    Sorts.successor


sortOfLevel : Level -> Result KernelError Level
sortOfLevel l =
    validateLevel l |> Result.andThen (levelSucc >> validateLevel)


levelLeq : Level -> Level -> Bool
levelLeq =
    Sorts.leq


levelToString : Level -> String
levelToString =
    Sorts.name []



-- ====== QUERIES ======


{-| Specialize the exact checked prelude declaration. Recheck the
specialization through the same formation operation as the prelude.
The private instance names cannot be introduced by client declarations.
No additional axiom or rule for equality is introduced here.
-}
primitiveInstance : Sorts.Instance -> VerifiedEnv -> Maybe VerifiedEnv
primitiveInstance inst ((VerifiedEnv data) as env) =
    let
        at name =
            Sorts.key name inst.levels

        parameter i ( q, name, ty ) =
            case ( ty, listGet i inst.levels ) of
                ( Sort (LType 0), Just level ) ->
                    ( q, name, Sort level )

                _ ->
                    ( q, name, ty )

        rename term =
            case term of
                Global name ->
                    if name == inst.family then
                        Global (at name)

                    else
                        term

                _ ->
                    mapChildren rename rename term

        constructor ctor =
            { name = at ctor.name
            , args = List.map (\( q, n, ty ) -> ( q, n, rename ty )) ctor.args
            , indexArgs = List.map rename ctor.indexArgs
            }

        specialize checked =
            let
                base =
                    checked.decl

                resultLevel =
                    if base.resultLevel == LProp then
                        LProp

                    else
                        List.foldl imax (LType 0) inst.levels

                decl =
                    { name = at inst.family
                    , params = List.indexedMap parameter base.params
                    , indices = base.indices
                    , ctors = List.map constructor base.ctors
                    , resultLevel = resultLevel
                    }
            in
            checkInductiveInternal checked.allowLargeElim checked.erasedMajor env decl |> Result.toMaybe
    in
    Dict.get inst.family data.inductives |> Maybe.andThen specialize


lookupChecked : String -> VerifiedEnv -> Maybe CheckedInd
lookupChecked name ((VerifiedEnv data) as env) =
    case Dict.get name data.inductives of
        Just ind ->
            Just ind

        Nothing ->
            case Sorts.instance name of
                Just inst ->
                    if inst.member == inst.family then
                        primitiveInstance inst env |> Maybe.andThen (\(VerifiedEnv local) -> Dict.get name local.inductives)

                    else
                        Nothing

                Nothing ->
                    Nothing


lookupInd : String -> VerifiedEnv -> Maybe IndDecl
lookupInd name env =
    lookupChecked name env |> Maybe.map .decl


inductiveGroup : String -> VerifiedEnv -> List IndDecl
inductiveGroup name env =
    case lookupChecked name env of
        Just entry ->
            List.filterMap (\key -> lookupInd key env) entry.group

        Nothing ->
            []


{-| Which parameters can safely contain a recursive occurrence? -}
parameterPositivity : String -> VerifiedEnv -> Maybe (List Bool)
parameterPositivity name env =
    lookupChecked name env |> Maybe.map .paramStrictlyPositive


lookupOpaque : String -> VerifiedEnv -> Maybe OpaqueDecl
lookupOpaque name (VerifiedEnv env) =
    Dict.get name env.opaques


lookupCtor : String -> VerifiedEnv -> Maybe { indName : String, ctorIndex : Int, ctor : CtorDecl }
lookupCtor name ((VerifiedEnv data) as env) =
    case Dict.get name data.ctors of
        Just ctor ->
            Just ctor

        Nothing ->
            Sorts.instance name
                |> Maybe.andThen (\inst -> primitiveInstance inst env)
                |> Maybe.andThen (\(VerifiedEnv local) -> Dict.get name local.ctors)


lookupDef : String -> VerifiedEnv -> Maybe DefDecl
lookupDef name (VerifiedEnv env) =
    case Scheme.resolve env.bounds name of
        Just ( key, specialize ) ->
            Dict.get key env.defs
                |> Maybe.map (\def -> { def | name = name, ty = specialize def.ty, body = specialize def.body })

        Nothing ->
            Nothing


lookupTheorem : String -> VerifiedEnv -> Maybe Term
lookupTheorem name (VerifiedEnv env) =
    case Scheme.resolve env.bounds name of
        Just ( key, specialize ) ->
            Dict.get key env.theorems |> Maybe.map specialize

        Nothing ->
            Nothing


{-| The elaborator needs the abstract signature to infer an instance.
The checker and evaluator always look up a particular instance.
-}
levelTemplate : String -> VerifiedEnv -> Maybe ( Int, Term )
levelTemplate name (VerifiedEnv env) =
    case Dict.get name env.bounds of
        Nothing ->
            Nothing

        Just costs ->
            let
                details ty =
                    ( List.length costs, ty )
            in
            case Dict.get name env.defs of
                Just def ->
                    Just (details def.ty)

                Nothing ->
                    Dict.get name env.theorems |> Maybe.map details


listTheorems : VerifiedEnv -> List ( String, Term )
listTheorems (VerifiedEnv env) =
    Dict.toList env.theorems


listDefs : VerifiedEnv -> List DefDecl
listDefs (VerifiedEnv env) =
    Dict.values env.defs


hasGlobal : String -> VerifiedEnv -> Bool
hasGlobal name (VerifiedEnv env) =
    Dict.member name env.inductives
        || Dict.member name env.opaques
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
    case initEnv of
        Ok env ->
            env

        Err _ ->
            VerifiedEnv
                { proofFuel = defaultFuel
                , inductives = Dict.empty
                , opaques = Dict.empty
                , ctors = Dict.empty
                , defs = Dict.empty
                , bounds = Dict.empty
                , guards = Dict.empty
                , theorems = Dict.empty
                , quotientUsers = Set.empty
                , history = []
                }


{-| Strict Result-returning initializer for the builtin verified environment
(0 axioms). Every builtin inductive, opaque effect family, definition, and
stdlib theorem is checked by the kernel; any failure returns `Err`.
-}
initEnv : Result KernelError VerifiedEnv
initEnv =
    let
        base =
            Ok
                (VerifiedEnv
                    { proofFuel = defaultFuel
                    , inductives = Dict.empty
                    , opaques = Dict.empty
                    , ctors = Dict.empty
                    , defs = Dict.empty
                    , bounds = Dict.empty
                    , guards = Dict.empty
                    , theorems = Dict.empty
                    , quotientUsers = Set.empty
                    , history = []
                    }
                )

        addBuiltin allowLarge erasedMajor ind resEnv =
            resEnv |> Result.andThen (\env -> checkInductiveInternal allowLarge erasedMajor env ind)

        addBuiltinOpaque opq resEnv =
            resEnv |> Result.andThen (\env -> checkOpaqueType env opq)

        addBuiltinDef def resEnv =
            resEnv |> Result.andThen (\env -> checkDef env def)

        addBuiltinThm name ty pf resEnv =
            resEnv |> Result.andThen (\env -> checkTheorem env name ty pf)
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
        -- ====== PHASE 3 CHECKED CORE PROOF STDLIB (0 AXIOMS) ======
        |> addBuiltinThm "notBoolInvolutive"
            (Pi QMany "b" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (Global "notBool") (App (Global "notBool") (Var 0)))) (Var 0)))
            (Lam QMany "b" (Global "Bool")
                (Rec
                    { indName = "Bool"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "x" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (Global "notBool") (App (Global "notBool") (Var 0)))) (Var 0))
                    , minors =
                        [ App (App (Global "Refl") (Global "Bool")) (Global "False")
                        , App (App (Global "Refl") (Global "Bool")) (Global "True")
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        |> addBuiltinThm "andBoolTrueRight"
            (Pi QMany "b" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "andBool") (Var 0)) (Global "True"))) (Var 0)))
            (Lam QMany "b" (Global "Bool")
                (Rec
                    { indName = "Bool"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "x" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "andBool") (Var 0)) (Global "True"))) (Var 0))
                    , minors =
                        [ App (App (Global "Refl") (Global "Bool")) (Global "False")
                        , App (App (Global "Refl") (Global "Bool")) (Global "True")
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        |> addBuiltinThm "andBoolFalseRight"
            (Pi QMany "b" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "andBool") (Var 0)) (Global "False"))) (Global "False")))
            (Lam QMany "b" (Global "Bool")
                (Rec
                    { indName = "Bool"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "x" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "andBool") (Var 0)) (Global "False"))) (Global "False"))
                    , minors =
                        [ App (App (Global "Refl") (Global "Bool")) (Global "False")
                        , App (App (Global "Refl") (Global "Bool")) (Global "False")
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        |> addBuiltinThm "orBoolFalseRight"
            (Pi QMany "b" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "orBool") (Var 0)) (Global "False"))) (Var 0)))
            (Lam QMany "b" (Global "Bool")
                (Rec
                    { indName = "Bool"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "x" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "orBool") (Var 0)) (Global "False"))) (Var 0))
                    , minors =
                        [ App (App (Global "Refl") (Global "Bool")) (Global "False")
                        , App (App (Global "Refl") (Global "Bool")) (Global "True")
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        |> addBuiltinThm "orBoolTrueRight"
            (Pi QMany "b" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "orBool") (Var 0)) (Global "True"))) (Global "True")))
            (Lam QMany "b" (Global "Bool")
                (Rec
                    { indName = "Bool"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "x" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "orBool") (Var 0)) (Global "True"))) (Global "True"))
                    , minors =
                        [ App (App (Global "Refl") (Global "Bool")) (Global "True")
                        , App (App (Global "Refl") (Global "Bool")) (Global "True")
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        |> addBuiltinThm "andBoolComm"
            (Pi QMany "a" (Global "Bool") (Pi QMany "b" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "andBool") (Var 1)) (Var 0))) (App (App (Global "andBool") (Var 0)) (Var 1)))))
            (Lam QMany "a" (Global "Bool")
                (Lam QMany "b" (Global "Bool")
                    (Rec
                        { indName = "Bool"
                        , motiveLevel = LProp
                        , params = []
                        , motive = Lam QMany "x" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "andBool") (Var 0)) (Var 1))) (App (App (Global "andBool") (Var 1)) (Var 0)))
                        , minors =
                            [ Rec
                                { indName = "Bool"
                                , motiveLevel = LProp
                                , params = []
                                , motive = Lam QMany "y" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (Global "False")) (App (App (Global "andBool") (Var 0)) (Global "False")))
                                , minors =
                                    [ App (App (Global "Refl") (Global "Bool")) (Global "False")
                                    , App (App (Global "Refl") (Global "Bool")) (Global "False")
                                    ]
                                , indices = []
                                , major = Var 0
                                }
                            , Rec
                                { indName = "Bool"
                                , motiveLevel = LProp
                                , params = []
                                , motive = Lam QMany "y" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (Var 0)) (App (App (Global "andBool") (Var 0)) (Global "True")))
                                , minors =
                                    [ App (App (Global "Refl") (Global "Bool")) (Global "False")
                                    , App (App (Global "Refl") (Global "Bool")) (Global "True")
                                    ]
                                , indices = []
                                , major = Var 0
                                }
                            ]
                        , indices = []
                        , major = Var 1
                        }
                    )
                )
            )
        |> addBuiltinThm "orBoolComm"
            (Pi QMany "a" (Global "Bool") (Pi QMany "b" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "orBool") (Var 1)) (Var 0))) (App (App (Global "orBool") (Var 0)) (Var 1)))))
            (Lam QMany "a" (Global "Bool")
                (Lam QMany "b" (Global "Bool")
                    (Rec
                        { indName = "Bool"
                        , motiveLevel = LProp
                        , params = []
                        , motive = Lam QMany "x" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (App (App (Global "orBool") (Var 0)) (Var 1))) (App (App (Global "orBool") (Var 1)) (Var 0)))
                        , minors =
                            [ Rec
                                { indName = "Bool"
                                , motiveLevel = LProp
                                , params = []
                                , motive = Lam QMany "y" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (Var 0)) (App (App (Global "orBool") (Var 0)) (Global "False")))
                                , minors =
                                    [ App (App (Global "Refl") (Global "Bool")) (Global "False")
                                    , App (App (Global "Refl") (Global "Bool")) (Global "True")
                                    ]
                                , indices = []
                                , major = Var 0
                                }
                            , Rec
                                { indName = "Bool"
                                , motiveLevel = LProp
                                , params = []
                                , motive = Lam QMany "y" (Global "Bool") (App (App (App (Global "Eq") (Global "Bool")) (Global "True")) (App (App (Global "orBool") (Var 0)) (Global "True")))
                                , minors =
                                    [ App (App (Global "Refl") (Global "Bool")) (Global "True")
                                    , App (App (Global "Refl") (Global "Bool")) (Global "True")
                                    ]
                                , indices = []
                                , major = Var 0
                                }
                            ]
                        , indices = []
                        , major = Var 1
                        }
                    )
                )
            )
        |> addBuiltinThm "addNatZeroRight"
            (Pi QMany "n" (Global "Nat") (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 0)) (Global "Zero"))) (Var 0)))
            (Lam QMany "n" (Global "Nat")
                (Rec
                    { indName = "Nat"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "k" (Global "Nat") (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 0)) (Global "Zero"))) (Var 0))
                    , minors =
                        [ App (App (Global "Refl") (Global "Nat")) (Global "Zero")
                        , Lam QMany "k" (Global "Nat")
                            (Lam QMany "ih" (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 0)) (Global "Zero"))) (Var 0))
                                (Rec
                                    { indName = "Eq"
                                    , motiveLevel = LProp
                                    , params = [ Global "Nat", App (App (Global "addNat") (Var 1)) (Global "Zero") ]
                                    , motive =
                                        Lam QZero "y" (Global "Nat")
                                            (Lam QZero "_" (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 2)) (Global "Zero"))) (Var 0))
                                                (App (App (App (Global "Eq") (Global "Nat")) (App (Global "Succ") (App (App (Global "addNat") (Var 3)) (Global "Zero")))) (App (Global "Succ") (Var 1)))
                                            )
                                    , minors = [ App (App (Global "Refl") (Global "Nat")) (App (Global "Succ") (App (App (Global "addNat") (Var 1)) (Global "Zero"))) ]
                                    , indices = [ Var 1 ]
                                    , major = Var 0
                                    }
                                )
                            )
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        |> addBuiltinThm "leNatTrans"
            (Pi QMany "a" (Global "Nat")
                (Pi QMany "b" (Global "Nat")
                    (Pi QMany "c" (Global "Nat")
                        (Pi QMany "hab" (App (App (Global "LeNat") (Var 2)) (Var 1))
                            (Pi QMany "hbc" (App (App (Global "LeNat") (Var 2)) (Var 1))
                                (App (App (Global "LeNat") (Var 4)) (Var 2))
                            )
                        )
                    )
                )
            )
            (Lam QMany "a" (Global "Nat")
                (Lam QMany "b" (Global "Nat")
                    (Lam QMany "c" (Global "Nat")
                        (Lam QMany "hab" (App (App (Global "LeNat") (Var 2)) (Var 1))
                            (Lam QMany "hbc" (App (App (Global "LeNat") (Var 2)) (Var 1))
                                (Rec
                                    { indName = "LeNat"
                                    , motiveLevel = LProp
                                    , params = [ Var 3 ]
                                    , motive =
                                        Lam QMany "k" (Global "Nat")
                                            (Lam QMany "_" (App (App (Global "LeNat") (Var 4)) (Var 0))
                                                (App (App (Global "LeNat") (Var 6)) (Var 1))
                                            )
                                    , minors =
                                        [ Var 1
                                        , Lam QMany "k" (Global "Nat")
                                            (Lam QMany "hk" (App (App (Global "LeNat") (Var 4)) (Var 0))
                                                (Lam QMany "ih" (App (App (Global "LeNat") (Var 6)) (Var 1))
                                                    (App (App (App (Global "LeSucc") (Var 7)) (Var 2)) (Var 0))
                                                )
                                            )
                                        ]
                                    , indices = [ Var 2 ]
                                    , major = Var 0
                                    }
                                )
                            )
                        )
                    )
                )
            )
        |> addBuiltinThm "leNatSuccSucc"
            (Pi QMany "a" (Global "Nat")
                (Pi QMany "b" (Global "Nat")
                    (Pi QMany "h" (App (App (Global "LeNat") (Var 1)) (Var 0))
                        (App (App (Global "LeNat") (App (Global "Succ") (Var 2))) (App (Global "Succ") (Var 1)))
                    )
                )
            )
            (Lam QMany "a" (Global "Nat")
                (Lam QMany "b" (Global "Nat")
                    (Lam QMany "h" (App (App (Global "LeNat") (Var 1)) (Var 0))
                        (Rec
                            { indName = "LeNat"
                            , motiveLevel = LProp
                            , params = [ Var 2 ]
                            , motive =
                                Lam QMany "k" (Global "Nat")
                                    (Lam QMany "_" (App (App (Global "LeNat") (Var 3)) (Var 0))
                                        (App (App (Global "LeNat") (App (Global "Succ") (Var 4))) (App (Global "Succ") (Var 1)))
                                    )
                            , minors =
                                [ App (Global "LeRefl") (App (Global "Succ") (Var 2))
                                , Lam QMany "k" (Global "Nat")
                                    (Lam QMany "hk" (App (App (Global "LeNat") (Var 3)) (Var 0))
                                        (Lam QMany "ih" (App (App (Global "LeNat") (App (Global "Succ") (Var 4))) (App (Global "Succ") (Var 1)))
                                            (App (App (App (Global "LeSucc") (App (Global "Succ") (Var 5))) (App (Global "Succ") (Var 2))) (Var 0))
                                        )
                                    )
                                ]
                            , indices = [ Var 1 ]
                            , major = Var 0
                            }
                        )
                    )
                )
            )
        -- Executable well-founded strong recursion on Nat (0 axioms, pure Nat.rec!)
        |> addBuiltinDef
            { name = "eqNatBool"
            , ty = Pi QMany "a" (Global "Nat") (Pi QMany "b" (Global "Nat") (Global "Bool"))
            , body =
                Lam QMany "a" (Global "Nat")
                    (Rec
                        { indName = "Nat"
                        , motiveLevel = LType 0
                        , params = []
                        , motive = Lam QMany "_" (Global "Nat") (Pi QMany "b" (Global "Nat") (Global "Bool"))
                        , minors =
                            [ Lam QMany "b" (Global "Nat")
                                (Rec
                                    { indName = "Nat"
                                    , motiveLevel = LType 0
                                    , params = []
                                    , motive = Lam QMany "_" (Global "Nat") (Global "Bool")
                                    , minors = [ Global "True", Lam QMany "_" (Global "Nat") (Lam QMany "_" (Global "Bool") (Global "False")) ]
                                    , indices = []
                                    , major = Var 0
                                    }
                                )
                            , Lam QMany "_" (Global "Nat")
                                (Lam QMany "ih" (Pi QMany "b" (Global "Nat") (Global "Bool"))
                                    (Lam QMany "b" (Global "Nat")
                                        (Rec
                                            { indName = "Nat"
                                            , motiveLevel = LType 0
                                            , params = []
                                            , motive = Lam QMany "_" (Global "Nat") (Global "Bool")
                                            , minors = [ Global "False", Lam QMany "b'" (Global "Nat") (Lam QMany "_" (Global "Bool") (App (Var 3) (Var 1))) ]
                                            , indices = []
                                            , major = Var 0
                                            }
                                        )
                                    )
                                )
                            ]
                        , indices = []
                        , major = Var 0
                        }
                    )
            , transparent = True
            }
        -- 3-tuple inductive (`Triple`)
        |> addBuiltin False False
            { name = "Triple"
            , params = [ ( QZero, "a", Sort (LType 0) ), ( QZero, "b", Sort (LType 0) ), ( QZero, "c", Sort (LType 0) ) ]
            , indices = []
            , resultLevel = LType 0
            , ctors =
                [ { name = "MkTriple"
                  , args = [ ( QMany, "first", Var 2 ), ( QMany, "second", Var 2 ), ( QMany, "third", Var 2 ) ]
                  , indexArgs = []
                  }
                ]
            }
        -- Opaque effect type families (ZERO recursors — cannot eliminate into Empty!)
        |> addBuiltinOpaque { name = "Cmd", params = [ ( QZero, "msg", Sort (LType 0) ) ], resultLevel = LType 0 }
        |> addBuiltinOpaque { name = "Sub", params = [ ( QZero, "msg", Sort (LType 0) ) ], resultLevel = LType 0 }
        |> addBuiltinOpaque { name = "Html", params = [ ( QZero, "msg", Sort (LType 0) ) ], resultLevel = LType 0 }
        |> addBuiltinOpaque
            { name = "Program"
            , params = [ ( QZero, "flags", Sort (LType 0) ), ( QZero, "model", Sort (LType 0) ), ( QZero, "msg", Sort (LType 0) ) ]
            , resultLevel = LType 0
            }
        |> addBuiltinOpaque { name = "JsonValue", params = [], resultLevel = LType 0 }
        -- Core Elm combinators
        |> addBuiltinDef
            { name = "Basics.identity"
            , ty = Pi QZero "a" (Sort (LType 0)) (Pi QMany "x" (Var 0) (Var 1))
            , body = Lam QZero "a" (Sort (LType 0)) (Lam QMany "x" (Var 0) (Var 0))
            , transparent = True
            }
        |> addBuiltinDef
            { name = "Basics.always"
            , ty = Pi QZero "a" (Sort (LType 0)) (Pi QZero "b" (Sort (LType 0)) (Pi QMany "x" (Var 1) (Pi QMany "_" (Var 1) (Var 3))))
            , body = Lam QZero "a" (Sort (LType 0)) (Lam QZero "b" (Sort (LType 0)) (Lam QMany "x" (Var 1) (Lam QMany "_" (Var 1) (Var 1))))
            , transparent = True
            }
        |> addBuiltinDef
            { name = "tupleFirst"
            , ty = Pi QZero "a" (Sort (LType 0)) (Pi QZero "b" (Sort (LType 0)) (Pi QMany "p" (App (App (Global "Pair") (Var 1)) (Var 0)) (Var 2)))
            , body =
                Lam QZero "a" (Sort (LType 0))
                    (Lam QZero "b" (Sort (LType 0))
                        (Lam QMany "p" (App (App (Global "Pair") (Var 1)) (Var 0))
                            (Rec
                                { indName = "Pair"
                                , motiveLevel = LType 0
                                , params = [ Var 2, Var 1 ]
                                , motive = Lam QMany "_" (App (App (Global "Pair") (Var 2)) (Var 1)) (Var 3)
                                , minors = [ Lam QMany "x" (Var 2) (Lam QMany "y" (Var 2) (Var 1)) ]
                                , indices = []
                                , major = Var 0
                                }
                            )
                        )
                    )
            , transparent = True
            }
        |> addBuiltinDef
            { name = "tupleSecond"
            , ty = Pi QZero "a" (Sort (LType 0)) (Pi QZero "b" (Sort (LType 0)) (Pi QMany "p" (App (App (Global "Pair") (Var 1)) (Var 0)) (Var 1)))
            , body =
                Lam QZero "a" (Sort (LType 0))
                    (Lam QZero "b" (Sort (LType 0))
                        (Lam QMany "p" (App (App (Global "Pair") (Var 1)) (Var 0))
                            (Rec
                                { indName = "Pair"
                                , motiveLevel = LType 0
                                , params = [ Var 2, Var 1 ]
                                , motive = Lam QMany "_" (App (App (Global "Pair") (Var 2)) (Var 1)) (Var 2)
                                , minors = [ Lam QMany "x" (Var 2) (Lam QMany "y" (Var 2) (Var 0)) ]
                                , indices = []
                                , major = Var 0
                                }
                            )
                        )
                    )
            , transparent = True
            }
        |> addBuiltinDef
            { name = "tuplePair"
            , ty = Pi QZero "a" (Sort (LType 0)) (Pi QZero "b" (Sort (LType 0)) (Pi QMany "x" (Var 1) (Pi QMany "y" (Var 1) (App (App (Global "Pair") (Var 3)) (Var 2)))))
            , body =
                Lam QZero "a" (Sort (LType 0))
                    (Lam QZero "b" (Sort (LType 0))
                        (Lam QMany "x" (Var 1)
                            (Lam QMany "y" (Var 1)
                                (App (App (App (App (Global "MkPair") (Var 3)) (Var 2)) (Var 1)) (Var 0))
                            )
                        )
                    )
            , transparent = True
            }
        -- addNatSuccRight : (m : Nat) -> (n : Nat) -> addNat m (Succ n) == Succ (addNat m n)
        |> addBuiltinThm "addNatSuccRight"
            (Pi QMany "m" (Global "Nat")
                (Pi QMany "n" (Global "Nat")
                    (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 1)) (App (Global "Succ") (Var 0)))) (App (Global "Succ") (App (App (Global "addNat") (Var 1)) (Var 0))))
                )
            )
            (Lam QMany "m" (Global "Nat")
                (Lam QMany "n" (Global "Nat")
                    (Rec
                        { indName = "Nat"
                        , motiveLevel = LProp
                        , params = []
                        , motive =
                            Lam QMany "k" (Global "Nat")
                                (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 0)) (App (Global "Succ") (Var 1)))) (App (Global "Succ") (App (App (Global "addNat") (Var 0)) (Var 1))))
                        , minors =
                            [ App (App (Global "Refl") (Global "Nat")) (App (Global "Succ") (Var 0))
                            , Lam QMany "k" (Global "Nat")
                                (Lam QMany "ih"
                                    (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 0)) (App (Global "Succ") (Var 1)))) (App (Global "Succ") (App (App (Global "addNat") (Var 0)) (Var 1))))
                                    (Rec
                                        { indName = "Eq"
                                        , motiveLevel = LProp
                                        , params = [ Global "Nat", App (App (Global "addNat") (Var 1)) (App (Global "Succ") (Var 2)) ]
                                        , motive =
                                            Lam QZero "y" (Global "Nat")
                                                (Lam QZero "_"
                                                    (App (App (App (Global "Eq") (Global "Nat")) (App (App (Global "addNat") (Var 2)) (App (Global "Succ") (Var 3)))) (Var 0))
                                                    (App (App (App (Global "Eq") (Global "Nat")) (App (Global "Succ") (App (App (Global "addNat") (Var 3)) (App (Global "Succ") (Var 4))))) (App (Global "Succ") (Var 1)))
                                                )
                                        , minors = [ App (App (Global "Refl") (Global "Nat")) (App (Global "Succ") (App (App (Global "addNat") (Var 1)) (App (Global "Succ") (Var 2)))) ]
                                        , indices = [ App (Global "Succ") (App (App (Global "addNat") (Var 1)) (Var 2)) ]
                                        , major = Var 0
                                        }
                                    )
                                )
                            ]
                        , indices = []
                        , major = Var 1
                        }
                    )
                )
            )
        -- leNatPredLe : (m : Nat) -> LeNat (predNat m) m
        |> addBuiltinThm "leNatPredLe"
            (Pi QMany "m" (Global "Nat") (App (App (Global "LeNat") (App (Global "predNat") (Var 0))) (Var 0)))
            (Lam QMany "m" (Global "Nat")
                (Rec
                    { indName = "Nat"
                    , motiveLevel = LProp
                    , params = []
                    , motive = Lam QMany "k" (Global "Nat") (App (App (Global "LeNat") (App (Global "predNat") (Var 0))) (Var 0))
                    , minors =
                        [ App (Global "LeRefl") (Global "Zero")
                        , Lam QMany "k" (Global "Nat")
                            (Lam QMany "_" (App (App (Global "LeNat") (App (Global "predNat") (Var 0))) (Var 0))
                                (App (App (App (Global "LeSucc") (Var 1)) (Var 1)) (App (Global "LeRefl") (Var 1)))
                            )
                        ]
                    , indices = []
                    , major = Var 0
                    }
                )
            )
        -- leNatPredSucc : (a : Nat) -> (b : Nat) -> LeNat (Succ a) (Succ b) -> LeNat a b
        |> addBuiltinThm "leNatPredSucc"
            (Pi QMany "a" (Global "Nat")
                (Pi QMany "b" (Global "Nat")
                    (Pi QMany "h" (App (App (Global "LeNat") (App (Global "Succ") (Var 1))) (App (Global "Succ") (Var 0)))
                        (App (App (Global "LeNat") (Var 2)) (Var 1))
                    )
                )
            )
            (Lam QMany "a" (Global "Nat")
                (Lam QMany "b" (Global "Nat")
                    (Lam QMany "h" (App (App (Global "LeNat") (App (Global "Succ") (Var 1))) (App (Global "Succ") (Var 0)))
                        (Rec
                            { indName = "LeNat"
                            , motiveLevel = LProp
                            , params = [ App (Global "Succ") (Var 2) ]
                            , motive =
                                Lam QMany "m" (Global "Nat")
                                    (Lam QMany "_" (App (App (Global "LeNat") (App (Global "Succ") (Var 3))) (Var 0))
                                        (App (App (Global "LeNat") (Var 4)) (App (Global "predNat") (Var 1)))
                                    )
                            , minors =
                                [ App (Global "LeRefl") (Var 2)
                                , Lam QMany "k" (Global "Nat")
                                    (Lam QMany "hk" (App (App (Global "LeNat") (App (Global "Succ") (Var 3))) (Var 0))
                                        (Lam QMany "ih" (App (App (Global "LeNat") (Var 4)) (App (Global "predNat") (Var 1)))
                                            (App
                                                (App
                                                    (App
                                                        (App (App (Global "leNatTrans") (Var 5)) (App (Global "predNat") (Var 2)))
                                                        (Var 2)
                                                    )
                                                    (Var 0)
                                                )
                                                (App (Global "leNatPredLe") (Var 2))
                                            )
                                        )
                                    )
                                ]
                            , indices = [ App (Global "Succ") (Var 1) ]
                            , major = Var 0
                            }
                        )
                    )
                )
            )
        -- wfNatRec : executable well-founded strong recursion on Nat (0 axioms, pure Nat.rec!)
        -- Type: (0 p : Nat -> Type 0) -> (step : (k : Nat) -> ((y : Nat) -> LtNat y k -> p y) -> p k) -> (n : Nat) -> p n
        |> addBuiltinDef
            { name = "wfNatRec"
            , ty =
                Pi QZero "p" (Pi QMany "_" (Global "Nat") (Sort (LType 0)))
                    (Pi QMany "step"
                        (Pi QMany "k" (Global "Nat")
                            (Pi QMany "rec" (Pi QMany "y" (Global "Nat") (Pi QMany "_" (App (App (Global "LtNat") (Var 0)) (Var 1)) (App (Var 3) (Var 1))))
                                (App (Var 2) (Var 1))
                            )
                        )
                        (Pi QMany "n" (Global "Nat") (App (Var 2) (Var 0)))
                    )
            , body =
                Lam QZero "p" (Pi QMany "_" (Global "Nat") (Sort (LType 0)))
                    (Lam QMany "step"
                        (Pi QMany "k" (Global "Nat")
                            (Pi QMany "rec" (Pi QMany "y" (Global "Nat") (Pi QMany "_" (App (App (Global "LtNat") (Var 0)) (Var 1)) (App (Var 3) (Var 1))))
                                (App (Var 2) (Var 1))
                            )
                        )
                        (Lam QMany "n" (Global "Nat")
                            -- Build `below : (k : Nat) -> (y : Nat) -> LtNat y k -> p y` via Nat.rec,
                            -- then return `step n (below n)`!
                            (App (App (Var 1) (Var 0))
                                (Rec
                                    { indName = "Nat"
                                    , motiveLevel = LType 0
                                    , params = []
                                    , motive =
                                        Lam QMany "k" (Global "Nat")
                                            (Pi QMany "y" (Global "Nat")
                                                (Pi QMany "_" (App (App (Global "LtNat") (Var 0)) (Var 1)) (App (Var 5) (Var 1)))
                                            )
                                    , minors =
                                        [ -- Zero: y < Zero is impossible via notSuccLeZero
                                          Lam QMany "y" (Global "Nat")
                                            (Lam QMany "h" (App (App (Global "LtNat") (Var 0)) (Global "Zero"))
                                                (Rec
                                                    { indName = "Empty"
                                                    , motiveLevel = LType 0
                                                    , params = []
                                                    , motive = Lam QZero "_" (Global "Empty") (App (Var 5) (Var 2))
                                                    , minors = []
                                                    , indices = []
                                                    , major = App (App (Global "notSuccLeZero") (Var 1)) (Var 0)
                                                    }
                                                )
                                            )
                                        , -- Succ k with ih : (y : Nat) -> LtNat y k -> p y:
                                          -- Branch on `eqNatBool y k` via Bool.rec convoy (0 axioms, Type 0 safe!)
                                          -- For y == k, call `step k ih`; for y < k, call `ih y`!
                                          -- Note: here we use a bounded Nat-recursion fuel step that directly calls `step y (ih_at_y)` via Nat.rec on `y`:
                                          -- actually even simpler: `below (Succ k) y h`: since `y <= k`, we can branch on `y`? No, we need `eqNatBool y k == True -> y == k`!
                                          -- Cleanest 0-axiom proof: use `LeNat.rec` on `LeNat (Succ y) (Succ k)`? No, LeNat is Prop!
                                          -- Even cleaner: build `below (Succ k) y h` by `Rec Nat` on `k` with `ih`!
                                          -- Wait: `step` ALREADY gives `p k` from `ih`! We just need `eqNatBoolTrue` (or `natDecEq`)!
                                          -- Let's use `step` directly on `y` via `ih` after `natDecEq`? Wait: `natDecEq` is 10 lines!
                                          -- Let's define `wfNatRec` cleanly using `eqNatBool` + `eqNatBoolSound`? Even simpler:
                                          -- `below k : (y : Nat) -> LtNat y k -> p y` does NOT even need `eqNatBool` if we prove `leNatPred`!
                                          -- Wait: why did we need `eqNatBool`? Because `y < Succ k` means `y == k \/ y < k` in `Prop`, and we can't eliminate `Or` into `Type 0`!
                                          -- So we DO branch on `eqNatBool y k : Bool` (computational!), and in `True` branch we have `eqNatBool y k == True` -> `Eq Nat y k` -> `Eq.rec` into `Type 0`!
                                          -- And in `False` branch we have `eqNatBool y k == False` + `LeNat (Succ y) (Succ k)` -> `LtNat y k` -> `ih y`!
                                          Lam QMany "k" (Global "Nat")
                                            (Lam QMany "ih" (Pi QMany "y" (Global "Nat") (Pi QMany "_" (App (App (Global "LtNat") (Var 0)) (Var 1)) (App (Var 5) (Var 1))))
                                                (Lam QMany "y" (Global "Nat")
                                                    (Lam QMany "h" (App (App (Global "LtNat") (Var 0)) (App (Global "Succ") (Var 2)))
                                                        (App (App (Var 5) (Var 1))
                                                            (Lam QMany "z" (Global "Nat")
                                                                (Lam QMany "hz" (App (App (Global "LtNat") (Var 0)) (Var 2))
                                                                    -- z < y and y < Succ k  ==>  z < k (pure Prop! via leNatTrans + leNatCancel!)
                                                                    -- Wait: `Succ z <= y` and `Succ y <= Succ k` ==> `Succ (Succ z) <= Succ k` ==> `Succ z <= k`!
                                                                    -- So `ih z <proof of LtNat z k>` has type `p z` WITHOUT EVER NEEDING eqNatBool OR Eq.rec!!
                                                                    (App (App (Var 4) (Var 1))
                                                                        (App
                                                                            (App (App (Global "leNatPredSucc") (App (Global "Succ") (Var 1))) (Var 5))
                                                                            (App
                                                                                (App
                                                                                    (App
                                                                                        (App (App (Global "leNatTrans") (App (Global "Succ") (App (Global "Succ") (Var 1)))) (App (Global "Succ") (Var 3)))
                                                                                        (App (Global "Succ") (Var 5))
                                                                                    )
                                                                                    (App (App (App (Global "leNatSuccSucc") (App (Global "Succ") (Var 1))) (Var 3)) (Var 0))
                                                                                )
                                                                                (Var 2)
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        ]
                                    , indices = []
                                    , major = Var 0
                                    }
                                )
                            )
                        )
                    )
            , transparent = True
            }



-- ====== FUEL-PROPAGATING EVALUATION (ZERO SYNTHETIC ERROR VALUES) ======


defaultFuel : Int
defaultFuel =
    500000


{-| A larger requested proof budget can pay for the conversion of the
generated proof too. A smaller search budget leaves routine typing and
dependency checks at their normal limit. This changes no declarations.
-}
withProofFuel : Int -> VerifiedEnv -> VerifiedEnv
withProofFuel requested (VerifiedEnv data) =
    VerifiedEnv { data | proofFuel = max defaultFuel requested }


reductionFuel : VerifiedEnv -> Int
reductionFuel (VerifiedEnv data) =
    data.proofFuel


{-| Evaluates a term in an environment of semantic values with explicit fuel.
Returns `Err OutOfFuel` or `Err (UnboundVar idx)` on failure — NEVER fabricates
a synthetic neutral value.
-}
eval : VerifiedEnv -> List Value -> Term -> Result KernelError Value
eval env envVals term =
    evalWithFuel (reductionFuel env) env envVals term |> Result.map Tuple.first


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

            QuotType a r ->
                evalWithFuel (fuel - 1) env envVals a
                    |> Result.andThen
                        (\( aVal, f1 ) ->
                            evalWithFuel f1 env envVals r
                                |> Result.map (\( rVal, f2 ) -> ( VQuotType aVal rVal, f2 ))
                        )

            QuotMk a r x ->
                evalWithFuel (fuel - 1) env envVals a
                    |> Result.andThen
                        (\( aVal, f1 ) ->
                            evalWithFuel f1 env envVals r
                                |> Result.andThen
                                    (\( rVal, f2 ) ->
                                        evalWithFuel f2 env envVals x
                                            |> Result.map (\( xVal, f3 ) -> ( VQuotMk aVal rVal xVal, f3 ))
                                    )
                        )

            QuotLift a r b f h q ->
                evalWithFuel (fuel - 1) env envVals a
                    |> Result.andThen
                        (\( aVal, f1 ) ->
                            evalWithFuel f1 env envVals r
                                |> Result.andThen
                                    (\( rVal, f2 ) ->
                                        evalWithFuel f2 env envVals b
                                            |> Result.andThen
                                                (\( bVal, f3 ) ->
                                                    evalWithFuel f3 env envVals f
                                                        |> Result.andThen
                                                            (\( fVal, f4 ) ->
                                                                evalWithFuel f4 env envVals h
                                                                    |> Result.andThen
                                                                        (\( hVal, f5 ) ->
                                                                            evalWithFuel f5 env envVals q
                                                                                |> Result.andThen
                                                                                    (\( qVal, f6 ) ->
                                                                                        case qVal of
                                                                                            VQuotMk _ _ xVal ->
                                                                                                vApp f6 env fVal xVal

                                                                                            VNeutral qNeu ->
                                                                                                Ok
                                                                                                    ( VNeutral
                                                                                                        (NQuotLift
                                                                                                            { a = aVal
                                                                                                            , r = rVal
                                                                                                            , b = bVal
                                                                                                            , f = fVal
                                                                                                            , h = hVal
                                                                                                            , q = qNeu
                                                                                                            }
                                                                                                        )
                                                                                                    , f6
                                                                                                    )

                                                                                            _ ->
                                                                                                Err (TypeMismatch "Quot.lift target is not a Quot value")
                                                                                    )
                                                                        )
                                                            )
                                                )
                                    )
                        )

            QuotSound a r x y rxy ->
                evalWithFuel (fuel - 1) env envVals a
                    |> Result.andThen
                        (\( aVal, f1 ) ->
                            evalWithFuel f1 env envVals r
                                |> Result.andThen
                                    (\( rVal, f2 ) ->
                                        evalWithFuel f2 env envVals x
                                            |> Result.andThen
                                                (\( xVal, f3 ) ->
                                                    evalWithFuel f3 env envVals y
                                                        |> Result.andThen
                                                            (\( yVal, f4 ) ->
                                                                evalWithFuel f4 env envVals rxy
                                                                    |> Result.map
                                                                        (\( rxyVal, f5 ) ->
                                                                            ( VNeutral
                                                                                (NQuotSound
                                                                                    { a = aVal
                                                                                    , r = rVal
                                                                                    , x = xVal
                                                                                    , y = yVal
                                                                                    , rxy = rxyVal
                                                                                    }
                                                                                )
                                                                            , f5
                                                                            )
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
evalGlobal env name =
    case lookupChecked name env of
        Just _ ->
            VInd name []

        Nothing ->
            case lookupCtor name env of
                Just _ ->
                    VCtor name []

                Nothing ->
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
    whnfIn fuel env emptyCtx val


whnfIn : Int -> VerifiedEnv -> Ctx -> Value -> Result KernelError ( Value, Int )
whnfIn fuel env ctx val =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case val of
            VNeutral neu ->
                whnfNeutralIn fuel env ctx neu

            _ ->
                Ok ( val, fuel )


{-| A case on the argument forces its constructor. Share that head with
the branch, including when the case compiler first names the scrutinee.
Walk past a lambda only if its argument is already in the application.
Do not force an ignored argument or one used only inside another branch.
-}
matchesArgument : List Value -> List Term -> Term -> Bool
matchesArgument pending domains term =
    case term of
        Rec r ->
            case r.major of
                Var index ->
                    index == List.length domains

                _ ->
                    False

        Lam _ _ ty body ->
            case pending of
                [] ->
                    False

                _ :: rest ->
                    matchesArgument rest (ty :: domains) body

        Let _ _ (Var index) body ->
            index == List.length domains && matchesArgument pending [] body

        App fn _ ->
            matchesArgument pending domains fn

        _ ->
            False


whnfNeutralIn : Int -> VerifiedEnv -> Ctx -> Neutral -> Result KernelError ( Value, Int )
whnfNeutralIn =
    whnfNeutralWith []


{-| Keep recursive calls neutral until the structural arguments expose
constructors. In particular, quoting a partially applied function or an
open term cannot unfold the same recursive equations indefinitely.
-}
readyToUnfold : VerifiedEnv -> Ctx -> List Value -> List Int -> Int -> Result KernelError ( Bool, Int )
readyToUnfold env ctx args positions fuel =
    case positions of
        [] ->
            Ok ( True, fuel )

        i :: rest ->
            case listGet i args of
                Nothing ->
                    Ok ( False, fuel )

                Just arg ->
                    whnfIn fuel env ctx arg
                        |> Result.andThen
                            (\( value, remaining ) ->
                                case value of
                                    VCtor _ _ ->
                                        readyToUnfold env ctx args rest remaining

                                    _ ->
                                        Ok ( False, remaining )
                            )


whnfNeutralWith : List Value -> Int -> VerifiedEnv -> Ctx -> Neutral -> Result KernelError ( Value, Int )
whnfNeutralWith pending fuel ((VerifiedEnv envData) as env) ctx neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case neu of
            NGlobal name ->
                case lookupDef name env of
                    Just def ->
                        let
                            unfold budget =
                                evalWithFuel (budget - 1) env [] def.body
                                    |> Result.andThen (\( v, f1 ) -> whnfIn f1 env ctx v)
                        in
                        if not def.transparent then
                            Ok ( VNeutral neu, fuel )

                        else
                            case Dict.get name envData.guards of
                                Nothing ->
                                    unfold fuel

                                Just positions ->
                                    readyToUnfold env ctx pending positions fuel
                                        |> Result.andThen
                                            (\( ready, budget ) ->
                                                if ready then
                                                    unfold budget

                                                else
                                                    Ok ( VNeutral neu, budget )
                                            )

                    Nothing ->
                        Ok ( VNeutral neu, fuel )

            NApp fn arg ->
                whnfNeutralWith (arg :: pending) (fuel - 1) env ctx fn
                    |> Result.andThen
                        (\( fnVal, f1 ) ->
                            case fnVal of
                                VLam q _ ty ((Closure _ body) as cl) ->
                                    let
                                        use ( v, f ) =
                                            evalClosure f env cl v
                                                |> Result.andThen (\( res, f2 ) -> whnfIn f2 env ctx res)
                                    in
                                    case ( q, ty, arg ) of
                                        ( QMany, VInd _ _, VNeutral _ ) ->
                                            if matchesArgument pending [] body then
                                                whnfIn f1 env ctx arg |> Result.andThen use

                                            else
                                                use ( arg, f1 )

                                        _ ->
                                            use ( arg, f1 )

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
                whnfNeutralIn (fuel - 1) env ctx r.major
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
                                        |> Result.andThen (\( res, f2 ) -> whnfIn f2 env ctx res)

                                VNeutral majorNeu ->
                                    -- Guarded Eq.rec reduction when endpoints x and y are definitionally equal
                                    -- in `ctx`: restores conversion transitivity and subject reduction!
                                    if Sorts.base r.indName == "Eq" then
                                        case ( r.params, r.indices, r.minors ) of
                                            ( [ _, xVal ], [ yVal ], [ minorVal ] ) ->
                                                case convertNoIrrel (f1 - 1) env ctx xVal yVal of
                                                    Ok () ->
                                                        whnfIn (f1 - 1) env ctx minorVal

                                                    Err (TypeMismatch _) ->
                                                        Ok ( VNeutral (NRec { r | major = majorNeu }), f1 )

                                                    Err (QuantityMismatch _) ->
                                                        Ok ( VNeutral (NRec { r | major = majorNeu }), f1 )

                                                    Err err ->
                                                        Err err

                                            _ ->
                                                Ok ( VNeutral (NRec { r | major = majorNeu }), f1 )

                                    else
                                        Ok ( VNeutral (NRec { r | major = majorNeu }), f1 )

                                _ ->
                                    Err (InvalidRecursorArity ("major premise of '" ++ r.indName ++ ".rec' is not a constructor or neutral"))
                        )

            NQuotLift ql ->
                whnfNeutralIn (fuel - 1) env ctx ql.q
                    |> Result.andThen
                        (\( qVal, f1 ) ->
                            case qVal of
                                VQuotMk _ _ xVal ->
                                    vApp f1 env ql.f xVal
                                        |> Result.andThen (\( res, f2 ) -> whnfIn f2 env ctx res)

                                VNeutral qNeu ->
                                    Ok ( VNeutral (NQuotLift { ql | q = qNeu }), f1 )

                                _ ->
                                    Err (TypeMismatch "Quot.lift target is not a Quot value")
                        )

            NQuotSound _ ->
                Ok ( VNeutral neu, fuel )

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
evalRec fuel env r =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case r.major of
            VCtor ctorName ctorAllArgs ->
                case ( lookupChecked r.indName env, lookupCtor ctorName env ) of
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
                                    vAppMany (fuel - 1) env minorFn fieldVals
                                        |> Result.andThen (applyRecursiveIHs env checkedInd.decl r ctorInfo.ctor.args fieldVals)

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


{-| A plain case analysis has the same eliminator as induction, but
does not use the recursive result. If the current minor discards that
argument, remove the binder by weakening and evaluate the body in the
original closure. No placeholder value enters the evaluator.
-}
applyRecursiveIHs :
    VerifiedEnv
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
    -> ( Value, Int )
    -> Result KernelError ( Value, Int )
applyRecursiveIHs env ind r ctorArgs fieldVals start =
    let
        applyOne scope field indices ( fn, f ) =
            let
                use () =
                    evalListWithFuel f env scope indices
                        |> Result.andThen
                            (\( ix, f1 ) -> evalRec f1 env { r | indices = ix, major = field })
                        |> Result.andThen (\( ih, f2 ) -> vApp f2 env fn ih)
            in
            case fn of
                VLam _ _ _ (Closure outer body) ->
                    if occursVar 0 body then
                        use ()

                    else
                        evalWithFuel (f - 1) env outer (shiftAbove 1 -1 body)

                _ ->
                    use ()

        go args vals scope current =
            case ( args, vals ) of
                ( ( _, _, argTy ) :: rest, field :: others ) ->
                    case isDirectRecArgWithParams ind argTy of
                        Just indices ->
                            applyOne scope field indices current
                                |> Result.andThen (go rest others (field :: scope))

                        Nothing ->
                            go rest others (field :: scope) current

                ( [], [] ) ->
                    Ok current

                _ ->
                    Err (InvalidRecursorArity ("wrong number of fields for '" ++ ind.name ++ ".rec'"))
    in
    go ctorArgs fieldVals (List.reverse r.params) start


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
isPropType fuel env ctx ty =
    if fuel <= 0 then
        Err OutOfFuel

    else
        whnfIn fuel env ctx ty
            |> Result.andThen
                (\( v, f1 ) ->
                    case v of
                        VSort _ ->
                            Ok False

                        VInd indName _ ->
                            case lookupChecked indName env of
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
                            inferNeutral f1 env ctx neu
                                |> Result.andThen (\( inferredTy, f2 ) -> whnfIn f2 env ctx inferredTy)
                                |> Result.map (\( w, _ ) -> w == VSort LProp)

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


contextFromTerms : Int -> VerifiedEnv -> List ( String, Quantity, Term ) -> Result KernelError ( Ctx, Int )
contextFromTerms fuel env entries =
    let
        build remaining ctx revEntries =
            case revEntries of
                [] ->
                    Ok ( ctx, remaining )

                ( name, q, ty ) :: rest ->
                    evalWithFuel remaining env ctx.envVals ty
                        |> Result.andThen (\( v, f ) -> build f (extendCtx name q v Nothing ctx) rest)
    in
    build fuel emptyCtx (List.reverse entries)


{-| Get the actual sort of a type during elaboration. Open contexts are
advisory. The kernel checks every closed declaration again in its own context.
-}
sortInCtx : VerifiedEnv -> List ( String, Quantity, Term ) -> Term -> Result KernelError Level
sortInCtx env entries term =
    contextFromTerms (reductionFuel env) env entries
        |> Result.andThen (\( ctx, _ ) -> inferSort env ctx term)


convertInCtx : VerifiedEnv -> List ( String, Quantity, Term ) -> Term -> Term -> Result KernelError ()
convertInCtx env =
    compareInCtx (reductionFuel env) env


compareInCtx : Int -> VerifiedEnv -> List ( String, Quantity, Term ) -> Term -> Term -> Result KernelError ()
compareInCtx fuel env elabCtx t1 t2 =
    contextFromTerms fuel env elabCtx
        |> Result.andThen
            (\( ctx, remaining ) ->
                evalWithFuel remaining env ctx.envVals t1
                    |> Result.andThen
                        (\( v1, f1 ) ->
                            evalWithFuel f1 env ctx.envVals t2
                                |> Result.andThen (\( v2, f2 ) -> convertNoIrrel f2 env ctx v1 v2)
                        )
            )


{-| Normalize an open term using the very same context, weak-head reduction
and quotation as conversion. The caller supplies the reduction budget.
-}
normalizeInCtx : Int -> VerifiedEnv -> List ( String, Quantity, Term ) -> Term -> Result KernelError Term
normalizeInCtx fuel env entries term =
    contextFromTerms fuel env entries
        |> Result.andThen
            (\( ctx, remaining ) ->
                evalWithFuel remaining env ctx.envVals term
                    |> Result.andThen (\( v, f ) -> quote UnfoldDefinitions f env ctx v)
            )


{-| Reduce only through these definitions. This view of the environment
never leaves normalization. A proof produced by the caller must still
check in the original environment. An opaque declaration stays opaque.
-}
simplifyInCtx : Int -> Set String -> VerifiedEnv -> List ( String, Quantity, Term ) -> Term -> Result KernelError Term
simplifyInCtx fuel names (VerifiedEnv data) =
    let
        keep name def =
            { def | transparent = def.transparent && Set.member name names }
    in
    normalizeInCtx fuel (VerifiedEnv { data | defs = Dict.map keep data.defs })


{-| Expose the outer connective without expanding functions in its
arguments. This is enough to introduce a binder or split a family.
-}
exposeInCtx : Int -> VerifiedEnv -> List ( String, Quantity, Term ) -> Term -> Result KernelError Term
exposeInCtx fuel env entries term =
    contextFromTerms fuel env entries
        |> Result.andThen
            (\( ctx, remaining ) ->
                evalWithFuel remaining env ctx.envVals term
                    |> Result.andThen (\( v, f ) -> whnfIn f env ctx v)
                    |> Result.andThen (\( v, f ) -> quote PreserveGlobals f env ctx v)
            )


convertNoIrrel : Int -> VerifiedEnv -> Ctx -> Value -> Value -> Result KernelError ()
convertNoIrrel fuel env ctx v1 v2 =
    if fuel <= 0 then
        Err OutOfFuel

    else
        let
            compareHeads () =
                whnfIn (fuel - 1) env ctx v1
                    |> Result.andThen
                        (\( w1, f1 ) ->
                            whnfIn f1 env ctx v2
                                |> Result.andThen (\( w2, f2 ) -> convertWhnf f2 env ctx w1 w2)
                        )
        in
        case ( v1, v2 ) of
            ( VNeutral n1, VNeutral n2 ) ->
                case convertNeutralFast (fuel - 1) env ctx n1 n2 of
                    Ok () ->
                        Ok ()

                    Err (TypeMismatch _) ->
                        compareHeads ()

                    Err (QuantityMismatch _) ->
                        compareHeads ()

                    Err err ->
                        Err err

            _ ->
                compareHeads ()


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

            ( VLam q name ty body, other ) ->
                convertLambda (fuel - 1) env ctx q name ty body other

            ( other, VLam q name ty body ) ->
                convertLambda (fuel - 1) env ctx q name ty body other

            ( VInd n1 args1, VInd n2 args2 ) ->
                if n1 /= n2 || List.length args1 /= List.length args2 then
                    Err (TypeMismatch ("inductive mismatch: " ++ n1 ++ " vs " ++ n2))

                else
                    convertSpine (fuel - 1) env ctx n1 args1 args2

            ( VCtor c1 args1, VCtor c2 args2 ) ->
                if c1 /= c2 || List.length args1 /= List.length args2 then
                    Err (TypeMismatch ("constructor mismatch: " ++ c1 ++ " vs " ++ c2))

                else
                    convertSpine (fuel - 1) env ctx c1 args1 args2

            ( VQuotType a1 r1, VQuotType a2 r2 ) ->
                convertNoIrrel (fuel - 1) env ctx a1 a2
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx r1 r2)

            ( VQuotMk a1 r1 x1, VQuotMk a2 r2 x2 ) ->
                convertNoIrrel (fuel - 1) env ctx a1 a2
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx r1 r2)
                    |> Result.andThen (\() -> convert (fuel - 1) env ctx a1 x1 x2)

            ( VNeutral n1, VNeutral n2 ) ->
                convertNeutralFast (fuel - 1) env ctx n1 n2

            _ ->
                Err (TypeMismatch "values are not definitionally equal")


{-| Eta may identify a lambda with an unapplied or partially applied
function only at the same domain and quantity. Evaluating both on a
fresh variable alone cannot detect a dropped multiplicity.
-}
convertLambda : Int -> VerifiedEnv -> Ctx -> Quantity -> String -> Value -> Closure -> Value -> Result KernelError ()
convertLambda fuel env ctx qty name dom body other =
    let
        compare q ty f =
            if q /= qty then
                Err (QuantityMismatch ("Lambda binder quantity mismatch on '" ++ name ++ "'"))

            else
                let
                    var =
                        VNeutral (NVar ctx.depth)

                    nextCtx =
                        extendCtx name qty dom Nothing ctx
                in
                convertNoIrrel f env ctx dom ty
                    |> Result.andThen (\() -> evalClosure f env body var)
                    |> Result.andThen
                        (\( b1, f1 ) ->
                            vApp f1 env other var
                                |> Result.andThen (\( b2, f2 ) -> convertNoIrrel f2 env nextCtx b1 b2)
                        )

        atFunctionType ( ty, f ) =
            whnfIn f env ctx ty
                |> Result.andThen
                    (\( head, remaining ) ->
                        case head of
                            VPi q _ arg _ ->
                                compare q arg remaining

                            _ ->
                                Err (TypeMismatch "eta requires a function")
                    )

        compareGlobal global args =
            inferGlobal fuel env global
                |> Result.andThen (applyType env ctx args)
                |> Result.andThen atFunctionType
    in
    case other of
        VLam q _ ty _ ->
            compare q ty fuel

        VNeutral neutral ->
            inferNeutral fuel env ctx neutral |> Result.andThen atFunctionType

        VInd global args ->
            compareGlobal global args

        VCtor global args ->
            compareGlobal global args

        _ ->
            Err (TypeMismatch "eta requires a function")


applyType : VerifiedEnv -> Ctx -> List Value -> ( Value, Int ) -> Result KernelError ( Value, Int )
applyType env ctx args ( ty, fuel ) =
    case args of
        [] ->
            Ok ( ty, fuel )

        x :: rest ->
            whnfIn fuel env ctx ty
                |> Result.andThen
                    (\( fn, f ) ->
                        case fn of
                            VPi _ _ _ cod ->
                                evalClosure f env cod x |> Result.andThen (applyType env ctx rest)

                            _ ->
                                Err (ExpectedPi "application on non-Pi")
                    )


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
                            inferNeutral (fuel - 1) env ctx f1
                                |> Result.andThen (\( fnTy, remaining ) -> whnfIn remaining env ctx fnTy)
                                |> Result.andThen
                                    (\( fnTy, remaining ) ->
                                        case fnTy of
                                            VPi _ _ dom _ ->
                                                convert remaining env ctx dom a1 a2

                                            _ ->
                                                Err (ExpectedPi "neutral application on non-Pi")
                                    )
                        )

            ( NRec r1, NRec r2 ) ->
                if r1.indName /= r2.indName || r1.motiveLevel /= r2.motiveLevel then
                    Err (TypeMismatch "recursor head mismatch")

                else
                    let
                        majorIsProp =
                            case lookupChecked r1.indName env of
                                Just ci ->
                                    ci.decl.resultLevel == LProp

                                Nothing ->
                                    False

                        checkMajor =
                            if majorIsProp then
                                Ok ()

                            else
                                convertNeutralFast (fuel - 1) env ctx r1.major r2.major
                    in
                    checkMajor
                        |> Result.andThen
                            (\() ->
                                convertSpine (fuel - 1) env ctx r1.indName
                                    (r1.params ++ r1.indices)
                                    (r2.params ++ r2.indices)
                            )
                        |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx r1.motive r2.motive)
                        |> Result.andThen
                            (\() ->
                                if r1.motiveLevel == LProp then
                                    Ok ()

                                else
                                    convertValueList (fuel - 1) env ctx r1.minors r2.minors
                            )

            ( NQuotLift q1, NQuotLift q2 ) ->
                -- Compare a, r, b, f, q; skip h (proof-irrelevant respectfulness proof)
                convertNoIrrel (fuel - 1) env ctx q1.a q2.a
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx q1.r q2.r)
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx q1.b q2.b)
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx q1.f q2.f)
                    |> Result.andThen (\() -> convertNeutralFast (fuel - 1) env ctx q1.q q2.q)

            ( NQuotSound s1, NQuotSound s2 ) ->
                convertNoIrrel (fuel - 1) env ctx s1.a s2.a
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx s1.r s2.r)
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx s1.x s2.x)
                    |> Result.andThen (\() -> convertNoIrrel (fuel - 1) env ctx s1.y s2.y)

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


{-| Instantiate each successive domain with the arguments already
compared. Both family indices and constructor fields can be proofs.
A quantity of zero by itself never makes arguments interchangeable.
-}
convertSpine : Int -> VerifiedEnv -> Ctx -> String -> List Value -> List Value -> Result KernelError ()
convertSpine fuel env ctx global args1 args2 =
    let
        go xs ys ( ty, f ) =
            case ( xs, ys ) of
                ( [], [] ) ->
                    Ok ()

                ( x :: xr, y :: yr ) ->
                    whnfIn f env ctx ty
                        |> Result.andThen
                            (\( fn, f1 ) ->
                                case fn of
                                    VPi _ _ dom cod ->
                                        convert f1 env ctx dom x y
                                            |> Result.andThen (\() -> evalClosure f1 env cod x)
                                            |> Result.andThen (go xr yr)

                                    _ ->
                                        Err (ExpectedPi ("too many arguments to " ++ global))
                            )

                _ ->
                    Err (TypeMismatch "argument list length mismatch")
    in
    inferGlobal fuel env global |> Result.andThen (go args1 args2)



-- ====== QTT LINEAR USAGE ALGEBRA ======


type alias LinearUsage =
    Usage (Set Int)


emptyUsage : LinearUsage
emptyUsage =
    ExactUsage Set.empty


toWild : LinearUsage -> LinearUsage
toWild u =
    WildUsage (usageSet u)


mustBeEmpty : Ctx -> LinearUsage -> Result KernelError ()
mustBeEmpty ctx u =
    let
        s =
            usageSet u
    in
    if Set.isEmpty s then
        Ok ()

    else
        let
            firstLvl =
                Set.toList s |> List.head |> Maybe.withDefault 0

            vName =
                lookupLevelName ctx firstLvl
        in
        Err (LinearVarPassedToUnrestricted vName)


mergeDisjoint : Ctx -> LinearUsage -> LinearUsage -> Result KernelError LinearUsage
mergeDisjoint ctx u1 u2 =
    let
        overlap =
            Set.intersect (usageSet u1) (usageSet u2)
    in
    case Rules.mergeSequence Set.union (Set.isEmpty overlap) u1 u2 of
        Just usage ->
            Ok usage

        Nothing ->
            let
                duplicate =
                    Set.toList overlap |> List.head |> Maybe.withDefault 0
            in
            Err (LinearVarUsedMultipleTimes (lookupLevelName ctx duplicate))


dischargeLinearVar : String -> Int -> LinearUsage -> Result KernelError LinearUsage
dischargeLinearVar name lvl usage =
    Rules.dischargeUsage (Set.member lvl) (Set.remove lvl) usage
        |> Result.fromMaybe (LinearVarNotUsed name)


leaveLambda : Int -> Mode -> Quantity -> String -> Int -> LinearUsage -> Result KernelError LinearUsage
leaveLambda applied mode qty name level usage =
    if mode == Erased then
        Ok emptyUsage

    else if qty == QOne then
        dischargeLinearVar name level usage |> Result.map (Rules.finishLambda (applied > 0))

    else
        Ok (Rules.finishLambda (applied > 0) usage)


mergeTwoBranches : LinearUsage -> LinearUsage -> Result KernelError LinearUsage
mergeTwoBranches left right =
    let
        subset a b =
            Set.isEmpty (Set.diff a b)
    in
    Rules.mergeAlternatives subset Set.union left right
        |> Result.fromMaybe LinearUsageMismatchAcrossBranches


mergeAllBranches : List LinearUsage -> Result KernelError LinearUsage
mergeAllBranches usages =
    case usages of
        [] ->
            Ok (WildUsage Set.empty)

        first :: rest ->
            List.foldl
                (\u acc -> acc |> Result.andThen (\a -> mergeTwoBranches a u))
                (Ok first)
                rest


lookupLevelName : Ctx -> Int -> String
lookupLevelName ctx lvl =
    let
        idx =
            ctx.depth - lvl - 1
    in
    case listGet idx ctx.entries of
        Just entry ->
            entry.name

        Nothing ->
            "#" ++ String.fromInt lvl



-- ====== BIDIRECTIONAL TYPE INFERENCE & QTT RELEVANCE / LINEARITY ======


infer : VerifiedEnv -> Term -> Result KernelError Value
infer env term =
    inferIn env emptyCtx Computational term |> Result.map Tuple.first


inferIn : VerifiedEnv -> Ctx -> Mode -> Term -> Result KernelError ( Value, LinearUsage )
inferIn env ctx mode term =
    case term of
        Var idx ->
            case listGet idx ctx.entries of
                Nothing ->
                    Err (UnboundVar idx)

                Just entry ->
                    if not (Rules.canUseVar (toRuleMode mode) (toRuleQty entry.qty)) then
                        Err (ErasedVarUsedInComputational entry.name)

                    else if mode == Erased then
                        Ok ( entry.ty, emptyUsage )

                    else
                        case entry.qty of
                            QZero ->
                                Err (ErasedVarUsedInComputational entry.name)

                            QOne ->
                                let
                                    lvl =
                                        ctx.depth - idx - 1
                                in
                                Ok ( entry.ty, ExactUsage (Set.singleton lvl) )

                            QMany ->
                                Ok ( entry.ty, emptyUsage )

        Global name ->
            inferGlobal (reductionFuel env) env name |> Result.map (\( ty, _ ) -> ( ty, emptyUsage ))

        Sort l ->
            sortOfLevel l |> Result.map (\v -> ( VSort v, emptyUsage ))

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
                                        |> Result.map (\v -> ( VSort (imax u v), emptyUsage ))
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
                                        binderLvl =
                                            ctx.depth

                                        nextCtx =
                                            extendCtx name q tyVal Nothing ctx
                                    in
                                    inferIn env nextCtx mode body
                                        |> Result.andThen
                                            (\( bodyTy, uBody ) ->
                                                leaveLambda 0 mode q name binderLvl uBody
                                                    |> Result.andThen
                                                        (\finalUsage ->
                                                            quote PreserveGlobals (reductionFuel env) env nextCtx bodyTy
                                                                |> Result.map (\quoted -> ( VPi q name tyVal (Closure ctx.envVals quoted), finalUsage ))
                                                        )
                                            )
                                )
                    )

        App fn arg ->
            inferIn env ctx mode fn
                |> Result.andThen
                    (\( fnTy, uFn ) ->
                        whnfIn (reductionFuel env) env ctx fnTy
                            |> Result.andThen
                                (\( fnTyW, f1 ) ->
                                    case fnTyW of
                                        VPi q _ dom cod ->
                                            isPropType f1 env ctx dom
                                                |> Result.andThen
                                                    (\domIsProp ->
                                                        let
                                                            argMode =
                                                                fromRuleMode (Rules.argCheckMode (toRuleMode mode) (toRuleQty q) domIsProp)
                                                        in
                                                        checkIn env ctx argMode arg dom
                                                            |> Result.andThen
                                                                (\uArg ->
                                                                    let
                                                                        mergedUsageRes =
                                                                            if mode == Erased || argMode == Erased then
                                                                                Ok uFn

                                                                            else
                                                                                case q of
                                                                                    QZero ->
                                                                                        Ok uFn

                                                                                    QOne ->
                                                                                        mergeDisjoint ctx uFn uArg

                                                                                    QMany ->
                                                                                        mustBeEmpty ctx uArg |> Result.map (\() -> uFn)
                                                                    in
                                                                    mergedUsageRes
                                                                        |> Result.andThen
                                                                            (\totalUsage ->
                                                                                eval env ctx.envVals arg
                                                                                    |> Result.andThen
                                                                                        (\argVal ->
                                                                                            evalClosure f1 env cod argVal
                                                                                                |> Result.map (\( resTy, _ ) -> ( resTy, totalUsage ))
                                                                                        )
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
                                    isPropType (reductionFuel env) env ctx tyVal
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
                                                        (\uVal ->
                                                            eval env ctx.envVals val
                                                                |> Result.andThen
                                                                    (\v ->
                                                                        let
                                                                            valUsesLinear =
                                                                                mode == Computational && valMode == Computational && not (Set.isEmpty (usageSet uVal))

                                                                            letQty =
                                                                                if valUsesLinear then
                                                                                    QOne

                                                                                else
                                                                                    QMany

                                                                            binderLvl =
                                                                                ctx.depth

                                                                            nextCtx =
                                                                                extendCtx name letQty tyVal (Just v) ctx
                                                                        in
                                                                        inferIn env nextCtx mode body
                                                                            |> Result.andThen
                                                                                (\( bodyTy, uBody ) ->
                                                                                    if valUsesLinear then
                                                                                        dischargeLinearVar name binderLvl uBody
                                                                                            |> Result.andThen (\uBodyClean -> mergeDisjoint ctx uVal uBodyClean)
                                                                                            |> Result.map (\uTot -> ( bodyTy, uTot ))

                                                                                    else
                                                                                        Ok ( bodyTy, uBody )
                                                                                )
                                                                    )
                                                        )
                                            )
                                )
                    )

        Rec r ->
            inferRec env ctx mode r

        QuotType a r ->
            checkIn env ctx Erased a (VSort (LType 0))
                |> Result.andThen
                    (\_ ->
                        eval env ctx.envVals a
                            |> Result.andThen
                                (\aVal ->
                                    let
                                        relExpectedTy =
                                            VPi QMany "_" aVal (Closure [ aVal ] (Pi QMany "_" (Var 1) (Sort LProp)))
                                    in
                                    checkIn env ctx Erased r relExpectedTy
                                        |> Result.map (\_ -> ( VSort (LType 0), emptyUsage ))
                                )
                    )

        QuotMk a r x ->
            checkIn env ctx Erased a (VSort (LType 0))
                |> Result.andThen
                    (\_ ->
                        eval env ctx.envVals a
                            |> Result.andThen
                                (\aVal ->
                                    let
                                        relExpectedTy =
                                            VPi QMany "_" aVal (Closure [ aVal ] (Pi QMany "_" (Var 1) (Sort LProp)))
                                    in
                                    checkIn env ctx Erased r relExpectedTy
                                        |> Result.andThen
                                            (\_ ->
                                                eval env ctx.envVals r
                                                    |> Result.andThen
                                                        (\rVal ->
                                                            checkIn env ctx mode x aVal
                                                                |> Result.andThen
                                                                    (\uX ->
                                                                        let
                                                                            linCheck =
                                                                                if mode == Computational then
                                                                                    mustBeEmpty ctx uX

                                                                                else
                                                                                    Ok ()
                                                                        in
                                                                        linCheck |> Result.map (\() -> ( VQuotType aVal rVal, emptyUsage ))
                                                                    )
                                                        )
                                            )
                                )
                    )

        QuotLift a r b f h q ->
            checkIn env ctx Erased a (VSort (LType 0))
                |> Result.andThen
                    (\_ ->
                        eval env ctx.envVals a
                            |> Result.andThen
                                (\aVal ->
                                    let
                                        relExpectedTy =
                                            VPi QMany "_" aVal (Closure [ aVal ] (Pi QMany "_" (Var 1) (Sort LProp)))
                                    in
                                    checkIn env ctx Erased r relExpectedTy
                                        |> Result.andThen
                                            (\_ ->
                                                eval env ctx.envVals r
                                                    |> Result.andThen
                                                        (\rVal ->
                                                            checkIn env ctx Erased b (VSort (LType 0))
                                                                |> Result.andThen
                                                                    (\_ ->
                                                                        eval env ctx.envVals b
                                                                            |> Result.andThen
                                                                                (\bVal ->
                                                                                    let
                                                                                        fExpectedTy =
                                                                                            VPi QMany "_" aVal (Closure [ bVal ] (Var 1))
                                                                                    in
                                                                                    checkIn env ctx mode f fExpectedTy
                                                                                        |> Result.andThen
                                                                                            (\uF ->
                                                                                                let
                                                                                                    linF =
                                                                                                        if mode == Computational then
                                                                                                            mustBeEmpty ctx uF

                                                                                                        else
                                                                                                            Ok ()
                                                                                                in
                                                                                                linF
                                                                                                    |> Result.andThen
                                                                                                        (\() ->
                                                                                                            eval env ctx.envVals f
                                                                                                                |> Result.andThen
                                                                                                                    (\fVal ->
                                                                                                                        -- h : (x : a) -> (y : a) -> r x y -> Eq b (f x) (f y)
                                                                                                                        -- clEnv = [ fVal, bVal, rVal, aVal ]
                                                                                                                        -- under x (Var 0): a is Var 4, r is Var 3, b is Var 2, f is Var 1
                                                                                                                        -- under y (Var 0): x is Var 1, f is Var 2, b is Var 3, r is Var 4, a is Var 5
                                                                                                                        -- under rxy (Var 0): y is Var 1, x is Var 2, f is Var 3, b is Var 4
                                                                                                                        let
                                                                                                                            hExpectedTy =
                                                                                                                                VPi QMany "x" aVal
                                                                                                                                    (Closure [ fVal, bVal, rVal, aVal ]
                                                                                                                                        (Pi QMany "y" (Var 4)
                                                                                                                                            (Pi QMany "_rxy"
                                                                                                                                                (App (App (Var 4) (Var 1)) (Var 0))
                                                                                                                                                (App
                                                                                                                                                    (App (App (Global "Eq") (Var 4)) (App (Var 3) (Var 2)))
                                                                                                                                                    (App (Var 3) (Var 1))
                                                                                                                                                )
                                                                                                                                            )
                                                                                                                                        )
                                                                                                                                    )
                                                                                                                        in
                                                                                                                        checkIn env ctx Erased h hExpectedTy
                                                                                                                            |> Result.andThen
                                                                                                                                (\_ ->
                                                                                                                                    checkIn env ctx mode q (VQuotType aVal rVal)
                                                                                                                                        |> Result.andThen
                                                                                                                                            (\uQ ->
                                                                                                                                                let
                                                                                                                                                    linQ =
                                                                                                                                                        if mode == Computational then
                                                                                                                                                            mustBeEmpty ctx uQ

                                                                                                                                                        else
                                                                                                                                                            Ok ()
                                                                                                                                                in
                                                                                                                                                linQ |> Result.map (\() -> ( bVal, emptyUsage ))
                                                                                                                                            )
                                                                                                                                )
                                                                                                                    )
                                                                                                        )
                                                                                            )
                                                                                )
                                                                    )
                                                        )
                                            )
                                )
                    )

        QuotSound a r x y rxy ->
            checkIn env ctx Erased a (VSort (LType 0))
                |> Result.andThen
                    (\_ ->
                        eval env ctx.envVals a
                            |> Result.andThen
                                (\aVal ->
                                    let
                                        relExpectedTy =
                                            VPi QMany "_" aVal (Closure [ aVal ] (Pi QMany "_" (Var 1) (Sort LProp)))
                                    in
                                    checkIn env ctx Erased r relExpectedTy
                                        |> Result.andThen
                                            (\_ ->
                                                eval env ctx.envVals r
                                                    |> Result.andThen
                                                        (\rVal ->
                                                            checkIn env ctx Erased x aVal
                                                                |> Result.andThen
                                                                    (\_ ->
                                                                        checkIn env ctx Erased y aVal
                                                                            |> Result.andThen
                                                                                (\_ ->
                                                                                    eval env ctx.envVals x
                                                                                        |> Result.andThen
                                                                                            (\xVal ->
                                                                                                eval env ctx.envVals y
                                                                                                    |> Result.andThen
                                                                                                        (\yVal ->
                                                                                                            vAppMany (reductionFuel env) env rVal [ xVal, yVal ]
                                                                                                                |> Result.andThen
                                                                                                                    (\( rxyExpected, _ ) ->
                                                                                                                        checkIn env ctx Erased rxy rxyExpected
                                                                                                                            |> Result.map
                                                                                                                                (\_ ->
                                                                                                                                    ( VInd "Eq" [ VQuotType aVal rVal, VQuotMk aVal rVal xVal, VQuotMk aVal rVal yVal ]
                                                                                                                                    , emptyUsage
                                                                                                                                    )
                                                                                                                                )
                                                                                                                    )
                                                                                                        )
                                                                                            )
                                                                                )
                                                                    )
                                                        )
                                            )
                                )
                    )


checkIn : VerifiedEnv -> Ctx -> Mode -> Term -> Value -> Result KernelError LinearUsage
checkIn =
    checkApplied 0


{-| Only the prefix explicitly supplied by a recursor is entered when
the branch runs. Any further lambda belongs to its returned value.
-}
checkApplied : Int -> VerifiedEnv -> Ctx -> Mode -> Term -> Value -> Result KernelError LinearUsage
checkApplied applied env ctx mode term expectedTy =
    isPropType (reductionFuel env) env ctx expectedTy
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
                        whnfIn (reductionFuel env) env ctx expectedTy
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
                                                                                        binderLvl =
                                                                                            ctx.depth

                                                                                        nextCtx =
                                                                                            extendCtx name q dom Nothing ctx
                                                                                    in
                                                                                    evalClosure f1 env cod (VNeutral (NVar ctx.depth))
                                                                                        |> Result.andThen
                                                                                            (\( codVal, _ ) ->
                                                                                                checkApplied (max 0 (applied - 1)) env nextCtx effectiveMode body codVal
                                                                                                    |> Result.andThen (leaveLambda applied effectiveMode q name binderLvl)
                                                                                            )
                                                                                )
                                                                    )
                                                        )

                                        _ ->
                                            Err (ExpectedPi "checking lambda against non-Pi type")
                                )

                    _ ->
                        inferIn env ctx effectiveMode term
                            |> Result.andThen
                                (\( actualTy, uTerm ) ->
                                    convertNoIrrel (reductionFuel env) env ctx actualTy expectedTy
                                        |> Result.map (\() -> uTerm)
                                )
            )


inferSort : VerifiedEnv -> Ctx -> Term -> Result KernelError Level
inferSort env ctx term =
    inferIn env ctx Erased term
        |> Result.andThen
            (\( ty, _ ) ->
                whnfIn (reductionFuel env) env ctx ty
                    |> Result.andThen
                        (\( tyW, _ ) ->
                            case tyW of
                                VSort l ->
                                    Ok l

                                _ ->
                                    Err (ExpectedSort "type expression does not have a Sort type")
                        )
            )


inferGlobal : Int -> VerifiedEnv -> String -> Result KernelError ( Value, Int )
inferGlobal fuel ((VerifiedEnv envData) as env) name =
    case lookupDef name env of
        Just def ->
            evalWithFuel fuel env [] def.ty

        Nothing ->
            case lookupTheorem name env of
                Just thmTy ->
                    evalWithFuel fuel env [] thmTy

                Nothing ->
                    case lookupChecked name env of
                        Just checkedInd ->
                            evalWithFuel fuel env [] (inductiveTypeTerm checkedInd.decl)

                        Nothing ->
                            case Dict.get name envData.opaques of
                                Just opq ->
                                    evalWithFuel fuel env [] (wrapPis opq.params (Sort opq.resultLevel))

                                Nothing ->
                                    case lookupCtor name env of
                                        Just ctorInfo ->
                                            case lookupChecked ctorInfo.indName env of
                                                Just checkedInd ->
                                                    evalWithFuel fuel env [] (ctorTypeTerm checkedInd.decl ctorInfo.ctor)

                                                Nothing ->
                                                    Err (UnknownGlobal ctorInfo.indName)

                                        Nothing ->
                                            Err (UnknownGlobal name)


{-| A stuck application can still have a dependent result type. Keep both
the open environment and the remaining fuel while finding its domain.
-}
inferNeutral : Int -> VerifiedEnv -> Ctx -> Neutral -> Result KernelError ( Value, Int )
inferNeutral fuel env ctx neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case neu of
            NVar lvl ->
                let
                    idx =
                        ctx.depth - lvl - 1
                in
                case listGet idx ctx.entries of
                    Just entry ->
                        Ok ( entry.ty, fuel )

                    Nothing ->
                        Err (UnboundVar idx)

            NGlobal name ->
                inferGlobal fuel env name

            NApp fn arg ->
                inferNeutral (fuel - 1) env ctx fn
                    |> Result.andThen (applyType env ctx [ arg ])

            NRec r ->
                vAppMany (fuel - 1) env r.motive (r.indices ++ [ VNeutral r.major ])

            NQuotLift ql ->
                Ok ( ql.b, fuel )

            NQuotSound qs ->
                Ok ( VInd "Eq" [ VQuotType qs.a qs.r, VQuotMk qs.a qs.r qs.x, VQuotMk qs.a qs.r qs.y ], fuel )


inferRec : VerifiedEnv -> Ctx -> Mode -> RecApp -> Result KernelError ( Value, LinearUsage )
inferRec env ctx mode r =
    case lookupChecked r.indName env of
        Nothing ->
            Err (UnknownGlobal r.indName)

        Just checkedInd ->
            let
                ind =
                    checkedInd.decl
            in
            if validateLevel r.motiveLevel /= Ok r.motiveLevel then
                case validateLevel r.motiveLevel of
                    Err err ->
                        Err err

                    Ok _ ->
                        Err (InvalidUniverseLevel -1)

            else if not (Rules.allowLargeElimRule (ind.resultLevel == LProp) (r.motiveLevel == LProp) checkedInd.allowLargeElim) then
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
                                                (\_ ->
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
                                                                checkMinors env ctx minorMode ind paramValsRev motiveVal ind.ctors r.minors []
                                                                    |> Result.andThen
                                                                        (\minorUsages ->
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
                                                                                                (\uMajor ->
                                                                                                    let
                                                                                                        totalUsageRes =
                                                                                                            if mode == Erased || r.motiveLevel == LProp then
                                                                                                                Ok emptyUsage

                                                                                                            else if List.isEmpty ind.ctors then
                                                                                                                -- 0-ctor Empty.rec: impossible branch absorbs remaining outer QOne obligations
                                                                                                                Ok (toWild uMajor)

                                                                                                            else if checkedInd.isRecursive then
                                                                                                                -- Recursive eliminator: minors may run 0..N times, so they MUST NOT capture outer QOne vars
                                                                                                                if List.all (\u -> Set.isEmpty (usageSet u)) minorUsages then
                                                                                                                    Ok uMajor

                                                                                                                else
                                                                                                                    Err LinearCapturedInRecursiveMinor

                                                                                                            else
                                                                                                                -- Non-recursive case split: additive branch equality, disjoint from major
                                                                                                                mergeAllBranches minorUsages
                                                                                                                    |> Result.andThen (\uBranches -> mergeDisjoint ctx uMajor uBranches)
                                                                                                    in
                                                                                                    totalUsageRes
                                                                                                        |> Result.andThen
                                                                                                            (\totalUsage ->
                                                                                                                eval env ctx.envVals r.major
                                                                                                                    |> Result.andThen
                                                                                                                        (\majorVal ->
                                                                                                                            vAppMany (reductionFuel env) env motiveVal (indexVals ++ [ majorVal ])
                                                                                                                                |> Result.map (\( resTy, _ ) -> ( resTy, totalUsage ))
                                                                                                                        )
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
                                (\_ ->
                                    eval env ctx.envVals t
                                        |> Result.andThen (\v -> checkTelescope env ctx mode restB restT (v :: envSoFar))
                                )
                    )

        _ ->
            Err (InvalidRecursorArity "telescope length mismatch")


{-| Specialize the same telescope used by the checker for proof search
and dependent pattern matching. The result is syntax, never evidence.
-}
recursorMotive : VerifiedEnv -> IndDecl -> Level -> List Term -> Term
recursorMotive env ind level params =
    let
        erased =
            lookupChecked ind.name env |> Maybe.map .erasedMajor |> Maybe.withDefault False
    in
    substitute 0 params (buildMotiveType ind erased level)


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
    -> List LinearUsage
    -> Result KernelError (List LinearUsage)
checkMinors env ctx mode ind paramValsRev motiveVal ctors minors acc =
    case ( ctors, minors ) of
        ( [], [] ) ->
            Ok (List.reverse acc)

        ( ctor :: restC, minor :: restM ) ->
            let
                minorTyTerm =
                    buildMinorType ind ctor

                applied =
                    List.length ctor.args
                        + List.length (List.filterMap (\( _, _, ty ) -> isDirectRecArgWithParams ind ty) ctor.args)
            in
            eval env (motiveVal :: paramValsRev) minorTyTerm
                |> Result.andThen
                    (\minorTyVal ->
                        checkApplied applied env ctx mode minor minorTyVal
                            |> Result.andThen (\uMinor -> checkMinors env ctx mode ind paramValsRev motiveVal restC restM (uMinor :: acc))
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


checkOpaqueType : VerifiedEnv -> OpaqueDecl -> Result KernelError VerifiedEnv
checkOpaqueType ((VerifiedEnv envData) as env) decl =
    if Sorts.reserved decl.name || hasGlobal decl.name env then
        Err (DuplicateGlobal decl.name)

    else if not (Scheme.closed (wrapPis decl.params (Sort decl.resultLevel))) then
        Err (ExpectedSort "An opaque declaration cannot bind universe variables.")

    else
        validateLevel decl.resultLevel
            |> Result.andThen
                (\_ ->
                    let
                        checkParams binders ctx =
                            case binders of
                                [] ->
                                    Ok ()

                                ( q, name, ty ) :: rest ->
                                    inferSort env ctx ty
                                        |> Result.andThen
                                            (\_ ->
                                                eval env ctx.envVals ty
                                                    |> Result.andThen (\tyVal -> checkParams rest (extendCtx name q tyVal Nothing ctx))
                                            )
                    in
                    checkParams decl.params emptyCtx
                        |> Result.map
                            (\() ->
                                VerifiedEnv
                                    { envData
                                        | opaques = Dict.insert decl.name decl envData.opaques
                                        , history = Opaque decl :: envData.history
                                    }
                            )
                )


checkInductive : VerifiedEnv -> IndDecl -> Result KernelError VerifiedEnv
checkInductive env decl =
    checkInductives env [ decl ]


{-| All the headers are checked in the old environment. Only fields can
refer to the new families. No constructor or partial result escapes the
block, including when the last member fails.
-}
checkInductives : VerifiedEnv -> List IndDecl -> Result KernelError VerifiedEnv
checkInductives env group =
    let
        reserved decl =
            Sorts.reserved decl.name || List.any (.name >> Sorts.reserved) decl.ctors

        closed decl =
            Scheme.closed (inductiveTypeTerm decl)
                && List.all (ctorTypeTerm decl >> Scheme.closed) decl.ctors
    in
    case List.filter reserved group of
        decl :: _ ->
            Err (DuplicateGlobal decl.name)

        [] ->
            if List.all closed group then
                checkBlock False False env group

            else
                Err (ExpectedSort "A custom inductive declaration cannot bind universe variables.")


checkInductiveInternal : Bool -> Bool -> VerifiedEnv -> IndDecl -> Result KernelError VerifiedEnv
checkInductiveInternal allowLarge erasedMajor env decl =
    checkBlock allowLarge erasedMajor env [ decl ]


checkBlock : Bool -> Bool -> VerifiedEnv -> List IndDecl -> Result KernelError VerifiedEnv
checkBlock allowLarge erasedMajor ((VerifiedEnv envData) as env) group =
    let
        names =
            List.map .name group

        allNames =
            names ++ List.concatMap (\decl -> List.map .name decl.ctors) group

        fresh pending seen =
            case pending of
                [] ->
                    Ok ()

                name :: more ->
                    if hasGlobal name env || Set.member name seen then
                        Err (DuplicateGlobal name)

                    else
                        fresh more (Set.insert name seen)

        checkHeader decl prior =
            prior
                |> Result.andThen
                    (\headers ->
                        checkInductiveHeader env decl
                            |> Result.map
                                (\( params, _ ) ->
                                    let
                                        recursive ctor =
                                            List.any (\( _, _, ty ) -> occursInGroup group ty) ctor.args

                                        entry =
                                            { decl = decl
                                            , group = names
                                            , allowLargeElim = allowLarge
                                            , erasedMajor = erasedMajor
                                            , isRecursive = List.any recursive decl.ctors
                                            , paramStrictlyPositive = List.map (always True) decl.params
                                            }
                                    in
                                    ( entry, params ) :: headers
                                )
                    )

        install headers =
            let
                withHeaders =
                    VerifiedEnv
                        { envData
                            | inductives =
                                List.foldl (\( entry, _ ) -> Dict.insert entry.decl.name entry) envData.inductives headers
                        }

                check ( entry, ctx ) result =
                    result
                        |> Result.andThen
                            (\() ->
                                List.foldl
                                    (\ctor ok -> ok |> Result.andThen (\() -> checkOneCtor withHeaders ctx group entry.decl ctor))
                                    (Ok ())
                                    entry.decl.ctors
                            )
            in
            List.foldl check (Ok ()) headers
                |> Result.map (\() -> publishInductives group allNames (positiveParameters group withHeaders))
    in
    fresh allNames Set.empty
        |> Result.andThen (\() -> List.foldr checkHeader (Ok []) group)
        |> Result.andThen install


{-| Start with all parameters positive. A negative use in one member can
invalidate a container position in another. Each pass either removes at
least one flag or returns the greatest fixed point.
-}
positiveParameters : List IndDecl -> VerifiedEnv -> VerifiedEnv
positiveParameters group ((VerifiedEnv data) as env) =
    let
        refine decl ( changed, entries ) =
            case Dict.get decl.name entries of
                Just entry ->
                    let
                        flags =
                            List.map2 (&&) entry.paramStrictlyPositive (computeParamPositivity env decl)
                    in
                    if entry.paramStrictlyPositive == flags then
                        ( changed, entries )

                    else
                        ( True, Dict.insert decl.name { entry | paramStrictlyPositive = flags } entries )

                Nothing ->
                    ( changed, entries )

        ( again, next ) =
            List.foldl refine ( False, data.inductives ) group
    in
    if again then
        positiveParameters group (VerifiedEnv { data | inductives = next })

    else
        env


publishInductives : List IndDecl -> List String -> VerifiedEnv -> VerifiedEnv
publishInductives group allNames (VerifiedEnv data) =
    let
        names =
            List.map .name group

        record decl =
            case group of
                _ :: _ :: _ ->
                    Mutual names decl

                _ ->
                    Inductive decl

        uses =
            termUsesQuotient data.quotientUsers

        fields =
            List.any (\( _, _, t ) -> uses t)

        depends decl =
            fields decl.params
                || fields decl.indices
                || List.any (\ctor -> fields ctor.args || List.any uses ctor.indexArgs) decl.ctors

        add decl ctors =
            List.indexedMap
                (\idx c -> ( c.name, { indName = decl.name, ctorIndex = idx, ctor = c } ))
                decl.ctors
                |> List.foldl (\( k, v ) -> Dict.insert k v) ctors
    in
    VerifiedEnv
        { data
            | history = List.foldl (\decl previous -> record decl :: previous) data.history group
            , ctors = List.foldl add data.ctors group
            , quotientUsers =
                if List.any depends group then
                    List.foldl Set.insert data.quotientUsers allNames

                else
                    data.quotientUsers
        }


mentionsFamily : String -> IndDecl -> Bool
mentionsFamily name decl =
    let
        fields =
            List.any (\( _, _, ty ) -> occursFreeGlobal name ty)
    in
    fields decl.params
        || fields decl.indices
        || List.any (\ctor -> fields ctor.args || List.any (occursFreeGlobal name) ctor.indexArgs) decl.ctors


occursInGroup : List IndDecl -> Term -> Bool
occursInGroup group term =
    List.any (\decl -> occursFreeGlobal decl.name term) group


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
    validateLevel decl.resultLevel
        |> Result.andThen
            (\_ ->
                checkTele decl.params emptyCtx
                    |> Result.andThen
                        (\ctxParams ->
                            checkTele decl.indices ctxParams
                                |> Result.map (\ctxAll -> ( ctxParams, ctxAll ))
                        )
            )


checkOneCtor : VerifiedEnv -> Ctx -> List IndDecl -> IndDecl -> CtorDecl -> Result KernelError ()
checkOneCtor env ctxParams group decl ctor =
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

                                else if q == QOne && occursInGroup group argTy then
                                    Err (LinearRecursiveField decl.name ctor.name)

                                else
                                    case checkOccurrences env (RecursiveGroup group numParams) argIdx Rules.StrictPos argTy of
                                        Just Rules.NonPositive ->
                                            Err (NonPositiveOccurrence decl.name ctor.name)

                                        Just Rules.NonUniform ->
                                            Err (NonUniformRecursiveParam decl.name ctor.name)

                                        Nothing ->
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

                else if List.any (occursInGroup group) ctor.indexArgs then
                    Err (NonPositiveOccurrence decl.name ctor.name)

                else
                    checkTelescope env ctxAfterArgs Erased decl.indices ctor.indexArgs ctxParams.envVals
                        |> Result.map (\_ -> ())
            )


type OccurrenceTarget
    = RecursiveGroup (List IndDecl) Int
    | Parameter


{-| Both the recursive family and each parameter follow the same paths.
For a parameter the starting depth is its de Bruijn index. For a family
it is the number of binders above the parameter telescope.
-}
checkOccurrences : VerifiedEnv -> OccurrenceTarget -> Int -> Rules.Polarity -> Term -> Maybe Rules.PositivityError
checkOccurrences env target depth polarity ty =
    let
        occurs =
            case target of
                RecursiveGroup group _ ->
                    occursInGroup group

                Parameter ->
                    occursVar depth

        invariant () =
            if occurs ty then
                Just Rules.NonPositive

            else
                Nothing

        argumentsOf name args =
            let
                flags =
                    lookupChecked name env
                        |> Maybe.map .paramStrictlyPositive
                        |> Maybe.withDefault []
            in
            Rules.checkArguments (checkOccurrences env target depth) polarity flags args
    in
    if not (Rules.isStrictlyPositive polarity) then
        invariant ()

    else
        case ty of
            Pi _ _ dom cod ->
                case checkOccurrences env target depth (Rules.flipPolarity polarity) dom of
                    Just problem ->
                        Just problem

                    Nothing ->
                        checkOccurrences env target (depth + 1) polarity cod

            Var _ ->
                Nothing

            _ ->
                case ( target, unrollApp ty ) of
                    ( RecursiveGroup group params, ( Global g, args ) ) ->
                        case List.filter (\decl -> decl.name == g) group of
                            member :: _ ->
                                let
                                    expected =
                                        List.range 0 (params - 1) |> List.map (\k -> Var (depth + params - 1 - k))
                                in
                                Rules.checkRecursiveUse
                                    (List.any occurs args)
                                    (List.length member.params == params && List.length args == params + List.length member.indices)
                                    (List.take params args == expected)

                            [] ->
                                argumentsOf g args

                    ( Parameter, ( Global g, args ) ) ->
                        argumentsOf g args

                    _ ->
                        invariant ()


{-| Computes whether each parameter `k` of `decl` is strictly positive across:

  0. All later parameter types, where `k` is already in scope,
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
                laterParamsOk =
                    List.drop (k + 1) decl.params
                        |> List.indexedMap (\offset ( _, _, ty ) -> isVarStrictlyPositive env offset ty)
                        |> List.all identity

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
            laterParamsOk && indicesOk && ctorsOk
    in
    List.range 0 (numParams - 1) |> List.map checkParam


isVarStrictlyPositive : VerifiedEnv -> Int -> Term -> Bool
isVarStrictlyPositive env index ty =
    checkOccurrences env Parameter index Rules.StrictPos ty == Nothing


{-| Check the signatures without the new names. The bodies see only
opaque declarations, so conversion cannot assume an unfolding equation
during checking. Only a successful descent check exposes the definitions.
-}
checkRecursive : VerifiedEnv -> List DefDecl -> Result KernelError VerifiedEnv
checkRecursive =
    checkRecursiveBlock Computations


{-| Check mutual proofs simultaneously. The signatures must state propositions
before any new name is in scope. Proofs can use each other only along the
same decreasing calls as ordinary functions, and always remain opaque.
-}
checkJointTheorems : VerifiedEnv -> List ( String, Term, Term ) -> Result KernelError VerifiedEnv
checkJointTheorems env proofs =
    checkRecursiveBlock Propositions env (List.map (\( name, ty, proof ) -> DefDecl name ty proof False) proofs)


type Block
    = Computations
    | Propositions


checkRecursiveBlock : Block -> VerifiedEnv -> List DefDecl -> Result KernelError VerifiedEnv
checkRecursiveBlock kind ((VerifiedEnv data) as env) defs =
    let
        header def result =
            result
                |> Result.andThen
                    (\prior ->
                        if Sorts.reserved def.name || hasGlobal def.name env || Dict.member def.name prior then
                            Err (DuplicateGlobal def.name)

                        else if not (Scheme.closed def.ty && Scheme.closed def.body) then
                            Err (ExpectedSort "A recursive block cannot bind universe variables.")

                        else
                            inferSort env emptyCtx def.ty
                                |> Result.andThen
                                    (\level ->
                                        if kind == Propositions && level /= LProp then
                                            Err (TheoremMustBeProp def.name)

                                        else
                                            Ok (Dict.insert def.name { def | transparent = False } prior)
                                    )
                    )

        bodies signatures =
            let
                opaque =
                    case kind of
                        Computations ->
                            VerifiedEnv { data | defs = Dict.union signatures data.defs }

                        Propositions ->
                            VerifiedEnv { data | theorems = Dict.union (Dict.map (\_ -> .ty) signatures) data.theorems }

                check def result =
                    result
                        |> Result.andThen
                            (\_ ->
                                case kind of
                                    Computations ->
                                        checkBody opaque def.ty def.body

                                    Propositions ->
                                        checkProposition opaque emptyCtx def.name def.ty def.body
                            )
            in
            List.foldl check (Ok ()) defs

        checkDescent () =
            Termination.check (terminationView env) (List.map (\def -> ( def.name, def.body )) defs)
                |> Result.mapError InvalidDescent

        publish guards =
            let
                block =
                    List.map (\def -> ( def.name, Dict.get def.name guards |> Maybe.withDefault [] )) defs

                uses =
                    termUsesQuotient data.quotientUsers

                depends def =
                    uses def.ty || uses def.body

                entry def =
                    case kind of
                        Computations ->
                            RecursiveDefinition block def

                        Propositions ->
                            JointTheorem block def.name def.ty def.body

                next =
                    { data
                        | history = List.foldl (\def earlier -> entry def :: earlier) data.history defs
                        , quotientUsers =
                            if List.any depends defs then
                                List.foldl (\def -> Set.insert def.name) data.quotientUsers defs

                            else
                                data.quotientUsers
                    }
            in
            case kind of
                Computations ->
                    VerifiedEnv
                        { next
                            | defs = List.foldl (\def -> Dict.insert def.name def) data.defs defs
                            , guards = List.foldl (\( key, positions ) -> Dict.insert key positions) data.guards block
                        }

                Propositions ->
                    VerifiedEnv { next | theorems = List.foldl (\def -> Dict.insert def.name def.ty) data.theorems defs }
    in
    List.foldl header (Ok Dict.empty) defs
        |> Result.andThen bodies
        |> Result.andThen checkDescent
        |> Result.map publish


terminationView : VerifiedEnv -> Termination.View
terminationView ((VerifiedEnv data) as env) =
    let
        shape ind ctor =
            let
                hypotheses =
                    List.filterMap (\( _, _, ty ) -> isDirectRecArgWithParams ind ty) ctor.args
            in
            ( List.length ctor.args, List.length hypotheses )

        inline name =
            case lookupDef name env of
                Just def ->
                    if def.transparent && not (Dict.member name data.guards) then
                        Just def.body

                    else
                        Nothing

                Nothing ->
                    Nothing
    in
    { application = unrollApp
    , occurs = occursFreeGlobal
    , branches = \name -> lookupInd name env |> Maybe.map (\ind -> List.map (shape ind) ind.ctors)
    , inline = inline
    }


checkDef : VerifiedEnv -> DefDecl -> Result KernelError VerifiedEnv
checkDef ((VerifiedEnv envData) as env) def =
    if Sorts.reserved def.name || hasGlobal def.name env then
        Err (DuplicateGlobal def.name)

    else
        checkBody env def.ty def.body
            |> Result.andThen (\() -> Scheme.declare envData.bounds def.name def.ty def.body |> Result.mapError ExpectedSort)
            |> Result.map
                (\bounds ->
                    let
                        nextQUsers =
                            if termUsesQuotient envData.quotientUsers def.ty || termUsesQuotient envData.quotientUsers def.body then
                                Set.insert def.name envData.quotientUsers

                            else
                                envData.quotientUsers
                    in
                    VerifiedEnv
                        { envData
                            | bounds = bounds
                            , defs = Dict.insert def.name def envData.defs
                            , history = Definition def :: envData.history
                            , quotientUsers = nextQUsers
                        }
                )


{-| Check a closed computation without adding it to the environment.
Used for intermediate terms during representation changes.
-}
checkBody : VerifiedEnv -> Term -> Term -> Result KernelError ()
checkBody env ty body =
    inferSort env emptyCtx ty
        |> Result.andThen (\_ -> eval env [] ty)
        |> Result.andThen (checkIn env emptyCtx Computational body)
        |> Result.map (always ())


checkFactInCtx : VerifiedEnv -> List ( String, Quantity, Term ) -> String -> Term -> Term -> Result KernelError ()
checkFactInCtx env entries name ty proof =
    contextFromTerms (reductionFuel env) env entries
        |> Result.andThen (\( ctx, _ ) -> checkProposition env ctx name ty proof)


checkProposition : VerifiedEnv -> Ctx -> String -> Term -> Term -> Result KernelError ()
checkProposition env ctx name ty proof =
    inferSort env ctx ty
        |> Result.andThen
            (\level ->
                if level /= LProp then
                    Err (TheoremMustBeProp name)

                else
                    eval env ctx.envVals ty
                        |> Result.andThen (checkIn env ctx Erased proof)
                        |> Result.map (always ())
            )


checkTheorem : VerifiedEnv -> String -> Term -> Term -> Result KernelError VerifiedEnv
checkTheorem ((VerifiedEnv envData) as env) name thmTy proof =
    if Sorts.reserved name || hasGlobal name env then
        Err (DuplicateGlobal name)

    else
        checkProposition env emptyCtx name thmTy proof
            |> Result.andThen (\() -> Scheme.declare envData.bounds name thmTy proof |> Result.mapError ExpectedSort)
            |> Result.map
                (\bounds ->
                    let
                        nextQUsers =
                            if termUsesQuotient envData.quotientUsers thmTy || termUsesQuotient envData.quotientUsers proof then
                                Set.insert name envData.quotientUsers

                            else
                                envData.quotientUsers
                    in
                    VerifiedEnv
                        { envData
                            | bounds = bounds
                            , theorems = Dict.insert name thmTy envData.theorems
                            , history = Theorem name thmTy proof :: envData.history
                            , quotientUsers = nextQUsers
                        }
                )


termUsesQuotient : Set String -> Term -> Bool
termUsesQuotient qUsers term =
    case term of
        Var _ ->
            False

        Global g ->
            Set.member (Sorts.base g) qUsers

        Sort _ ->
            False

        Pi _ _ dom cod ->
            termUsesQuotient qUsers dom || termUsesQuotient qUsers cod

        Lam _ _ ty body ->
            termUsesQuotient qUsers ty || termUsesQuotient qUsers body

        App f a ->
            termUsesQuotient qUsers f || termUsesQuotient qUsers a

        Let _ ty val body ->
            termUsesQuotient qUsers ty || termUsesQuotient qUsers val || termUsesQuotient qUsers body

        Rec r ->
            Set.member r.indName qUsers
                || List.any (termUsesQuotient qUsers) r.params
                || termUsesQuotient qUsers r.motive
                || List.any (termUsesQuotient qUsers) r.minors
                || List.any (termUsesQuotient qUsers) r.indices
                || termUsesQuotient qUsers r.major

        QuotType a r ->
            termUsesQuotient qUsers a || termUsesQuotient qUsers r

        QuotMk a r x ->
            termUsesQuotient qUsers a || termUsesQuotient qUsers r || termUsesQuotient qUsers x

        QuotLift a r b f h q ->
            termUsesQuotient qUsers a
                || termUsesQuotient qUsers r
                || termUsesQuotient qUsers b
                || termUsesQuotient qUsers f
                || termUsesQuotient qUsers h
                || termUsesQuotient qUsers q

        QuotSound _ _ _ _ _ ->
            True



-- ====== QUOTATION & DE BRUIJN UTILITIES ======


type QuoteMode
    = PreserveGlobals
    | UnfoldDefinitions


quote : QuoteMode -> Int -> VerifiedEnv -> Ctx -> Value -> Result KernelError Term
quote mode fuel env ctx val =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case mode of
            PreserveGlobals ->
                quoteHead mode fuel env ctx val

            UnfoldDefinitions ->
                whnfIn fuel env ctx val
                    |> Result.andThen (\( w, remaining ) -> quoteHead mode remaining env ctx w)


quoteHead : QuoteMode -> Int -> VerifiedEnv -> Ctx -> Value -> Result KernelError Term
quoteHead mode fuel env ctx val =
    case val of
        VSort l ->
            Ok (Sort l)

        VPi q name dom cod ->
            quote mode (fuel - 1) env ctx dom
                |> Result.andThen
                    (\qDom ->
                        evalClosure (fuel - 1) env cod (VNeutral (NVar ctx.depth))
                            |> Result.andThen
                                (\( cVal, f1 ) ->
                                    quote mode f1 env (extendCtx name q dom Nothing ctx) cVal
                                        |> Result.map (\qCod -> Pi q name qDom qCod)
                                )
                    )

        VLam q name ty cl ->
            quote mode (fuel - 1) env ctx ty
                |> Result.andThen
                    (\qTy ->
                        evalClosure (fuel - 1) env cl (VNeutral (NVar ctx.depth))
                            |> Result.andThen
                                (\( bVal, f1 ) ->
                                    quote mode f1 env (extendCtx name q ty Nothing ctx) bVal
                                        |> Result.map (\qBody -> Lam q name qTy qBody)
                                )
                    )

        VInd name args ->
            quoteList mode (fuel - 1) env ctx args
                |> Result.map (\qArgs -> List.foldl (\a f -> App f a) (Global name) qArgs)

        VCtor name args ->
            quoteList mode (fuel - 1) env ctx args
                |> Result.map (\qArgs -> List.foldl (\a f -> App f a) (Global name) qArgs)

        VQuotType a r ->
            Result.map2 QuotType
                (quote mode (fuel - 1) env ctx a)
                (quote mode (fuel - 1) env ctx r)

        VQuotMk a r x ->
            Result.map3 QuotMk
                (quote mode (fuel - 1) env ctx a)
                (quote mode (fuel - 1) env ctx r)
                (quote mode (fuel - 1) env ctx x)

        VNeutral neu ->
            quoteNeutral mode (fuel - 1) env ctx neu


quoteList : QuoteMode -> Int -> VerifiedEnv -> Ctx -> List Value -> Result KernelError (List Term)
quoteList mode fuel env ctx vals =
    let
        go vs acc =
            case vs of
                [] ->
                    Ok (List.reverse acc)

                v :: rest ->
                    quote mode fuel env ctx v
                        |> Result.andThen (\qt -> go rest (qt :: acc))
    in
    go vals []


quoteNeutral : QuoteMode -> Int -> VerifiedEnv -> Ctx -> Neutral -> Result KernelError Term
quoteNeutral mode fuel env ctx neu =
    if fuel <= 0 then
        Err OutOfFuel

    else
        case neu of
            NVar lvl ->
                if lvl < 0 || lvl >= ctx.depth then
                    Err (UnboundVar (ctx.depth - lvl - 1))

                else
                    Ok (Var (ctx.depth - lvl - 1))

            NGlobal name ->
                Ok (Global name)

            NApp fn arg ->
                Result.map2 App
                    (quoteNeutral mode (fuel - 1) env ctx fn)
                    (quote mode (fuel - 1) env ctx arg)

            NRec r ->
                quoteList mode (fuel - 1) env ctx r.params
                    |> Result.andThen
                        (\qParams ->
                            quote mode (fuel - 1) env ctx r.motive
                                |> Result.andThen
                                    (\qMotive ->
                                        quoteList mode (fuel - 1) env ctx r.minors
                                            |> Result.andThen
                                                (\qMinors ->
                                                    quoteList mode (fuel - 1) env ctx r.indices
                                                        |> Result.andThen
                                                            (\qIndices ->
                                                                quoteNeutral mode (fuel - 1) env ctx r.major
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

            NQuotLift ql ->
                quote mode (fuel - 1) env ctx ql.a
                    |> Result.andThen
                        (\qa ->
                            quote mode (fuel - 1) env ctx ql.r
                                |> Result.andThen
                                    (\qr ->
                                        quote mode (fuel - 1) env ctx ql.b
                                            |> Result.andThen
                                                (\qb ->
                                                    quote mode (fuel - 1) env ctx ql.f
                                                        |> Result.andThen
                                                            (\qf ->
                                                                quote mode (fuel - 1) env ctx ql.h
                                                                    |> Result.andThen
                                                                        (\qh ->
                                                                            quoteNeutral mode (fuel - 1) env ctx ql.q
                                                                                |> Result.map (\qq -> QuotLift qa qr qb qf qh qq)
                                                                        )
                                                            )
                                                )
                                    )
                        )

            NQuotSound qs ->
                quote mode (fuel - 1) env ctx qs.a
                    |> Result.andThen
                        (\qa ->
                            quote mode (fuel - 1) env ctx qs.r
                                |> Result.andThen
                                    (\qr ->
                                        quote mode (fuel - 1) env ctx qs.x
                                            |> Result.andThen
                                                (\qx ->
                                                    quote mode (fuel - 1) env ctx qs.y
                                                        |> Result.andThen
                                                            (\qy ->
                                                                quote mode (fuel - 1) env ctx qs.rxy
                                                                    |> Result.map (\qrxy -> QuotSound qa qr qx qy qrxy)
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

        QuotType a r ->
            occursFreeGlobal name a || occursFreeGlobal name r

        QuotMk a r x ->
            occursFreeGlobal name a || occursFreeGlobal name r || occursFreeGlobal name x

        QuotLift a r b f h q ->
            occursFreeGlobal name a
                || occursFreeGlobal name r
                || occursFreeGlobal name b
                || occursFreeGlobal name f
                || occursFreeGlobal name h
                || occursFreeGlobal name q

        QuotSound a r x y rxy ->
            occursFreeGlobal name a
                || occursFreeGlobal name r
                || occursFreeGlobal name x
                || occursFreeGlobal name y
                || occursFreeGlobal name rxy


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

        QuotType a r ->
            occursVar target a || occursVar target r

        QuotMk a r x ->
            occursVar target a || occursVar target r || occursVar target x

        QuotLift a r b f h q ->
            occursVar target a
                || occursVar target r
                || occursVar target b
                || occursVar target f
                || occursVar target h
                || occursVar target q

        QuotSound a r x y rxy ->
            occursVar target a
                || occursVar target r
                || occursVar target x
                || occursVar target y
                || occursVar target rxy
