module FormElm.KernelTest exposing (suite)

{-| Adversarial soundness and positive tests for `FormElm.Kernel`.

Verifies:
  - Built-in inductives (`Empty`, `Nat`, `List`, `Eq`) and user-defined `Vec` GADT
  - `safeHead : (0 a : Type 0) -> (0 n : Nat) -> Vec a (Succ n) -> a` with ZERO axioms
  - `appendAssoc` raw Core proof verified by the kernel
  - Rejection of negative datatype `Knot` (`Roll (Knot a -> a)`)
  - Rejection of disguised negative datatype `Contra` / `Negative`
  - Rejection of Hurkens-style universe collapse (`U : Type 0 = Pack (Type 0)`)
  - Rejection of `Prop` large elimination (`Secret : Prop = Pack Bool` -> `Bool`)
  - Rejection of `QZero` variable escaping into computational position
  - Rejection of `Vec a Zero` == `Vec a (Succ Zero)` (QTT `0` indices stay distinct!)
  - Rejection of `Empty == TrueProp` (`Prop` irrelevance NEVER conflates propositions!)
-}

import Expect
import FormElm.Kernel as K
import FormElm.Kernel.Context exposing (Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Primitive as Primitive
import FormElm.Kernel.Scope as Scope
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import Fuzz
import Test exposing (Test, describe, fuzz2, test)


suite : Test
suite =
    describe "FormElm.Kernel"
        [ positiveTests
        , adversarialSoundnessTests
        ]


positiveTests : Test
positiveTests =
    describe "Positive kernel checks"
        [ test "emptyEnv contains built-in inductives" <|
            \_ ->
                [ K.lookupInd "Empty" K.emptyEnv
                , K.lookupInd "Nat" K.emptyEnv
                , K.lookupInd "List" K.emptyEnv
                , K.lookupInd "Eq" K.emptyEnv
                ]
                    |> List.all ((/=) Nothing)
                    |> Expect.equal True
        , fuzz2 (Fuzz.intRange 0 48) (Fuzz.intRange 0 48) "constructor results supply parameters outside the fields in declaration order" <|
            \parameters fields ->
                let
                    params =
                        List.repeat parameters ( QZero, "a", Sort (LType 0) )

                    args =
                        List.repeat fields ( QMany, "x", Global "Nat" )

                    ctor =
                        { name = "Make", args = args, indexArgs = [ Global "Zero" ] }

                    ind =
                        { name = "Indexed"
                        , params = params
                        , indices = [ ( QZero, "n", Global "Nat" ) ]
                        , resultLevel = LType 0
                        , ctors = [ ctor ]
                        }

                    variables =
                        List.range 0 (parameters - 1)
                            |> List.map (\i -> Var (fields + parameters - 1 - i))

                    result =
                        List.foldl (\arg fn -> App fn arg) (Global "Indexed") (variables ++ ctor.indexArgs)
                in
                Primitive.ctorTypeTerm ind ctor
                    |> Expect.equal (List.foldr (\( q, name, ty ) -> Pi q name ty) result (params ++ args))
        , test "a theorem checked by beta conversion keeps its original statement and old environment" <|
            \_ ->
                let
                    name =
                        "betaClaim"

                    claim argument =
                        App (Lam QMany "P" (Sort LProp) (Var 0)) (Global argument)

                    proof =
                        Global "Triv"

                    check env argument =
                        K.checkTheorem env name (claim argument) proof
                in
                case ( K.initEnv, check K.emptyEnv "TrueProp", check K.emptyEnv "Empty" ) of
                    ( Ok initial, Ok extended, Err (TypeMismatch _) ) ->
                        Expect.all
                            [ \_ -> K.lookupTheorem name initial |> Expect.equal Nothing
                            , \_ -> K.lookupTheorem name extended |> Expect.equal (Just (claim "TrueProp"))
                            , \_ -> K.lookupDef name extended |> Expect.equal Nothing
                            , \_ -> K.usesQuotient extended |> Expect.equal False
                            , \_ ->
                                K.declarations extended
                                    |> Expect.equal (K.declarations initial ++ [ K.Theorem name (claim "TrueProp") proof ])
                            , \_ ->
                                check extended "Empty"
                                    |> Result.map (always ())
                                    |> Expect.equal (Err (DuplicateGlobal name))
                            , \_ ->
                                K.checkTheorem initial name (claim "TrueProp") (Global name)
                                    |> Result.map (always ())
                                    |> Expect.equal (Err (UnknownGlobal name))
                            ]
                            ()

                    ( Err reason, _, _ ) ->
                        Expect.fail (K.errorToString reason)

                    ( _, Err reason, _ ) ->
                        Expect.fail (K.errorToString reason)

                    ( _, _, Err reason ) ->
                        Expect.fail ("Wrong rejection for the empty proposition: " ++ K.errorToString reason)

                    ( _, _, Ok _ ) ->
                        Expect.fail "Triv incorrectly established the empty proposition"
        , test "the last available binder is usable exactly once" <|
            \_ ->
                let
                    limit =
                        9007199254740991

                    binder body =
                        Lam QMany "x" (Global "Nat") body
                in
                [ Scope.outside (limit - 1) (binder (Var (limit - 1)))
                , Scope.outside limit (binder (Var 0))
                , Scope.outside (limit - 1) (binder (binder (Var 0)))
                , Scope.outside 0 (Let "x" (Global "Nat") (Var 0) (Var 0))
                , Scope.outside 0 (Let "x" (Global "Nat") (Global "Zero") (Var 0))
                ]
                    |> Expect.equal [ False, True, True, True, False ]
        , test "an erased local hypothesis is available to a fact and cannot escape into a theorem" <|
            \_ ->
                let
                    claim =
                        Global "TrueProp"
                in
                Expect.all
                    [ \_ ->
                        K.checkFactInCtx K.emptyEnv [ ( "h", QZero, claim ) ] "local" claim (Var 0)
                            |> Expect.equal (Ok ())
                    , \_ ->
                        K.checkTheorem K.emptyEnv "closed" claim (Var 0)
                            |> Result.map (always ())
                            |> Expect.equal (Err (UnboundVar 0))
                    ]
                    ()
        , test "a local proposition retains its value under a lambda and its original syntax in history" <|
            \_ ->
                let
                    name =
                        "truth"

                    equality rhs =
                        App (App (App (Global "Eq") (Global "Bool")) (Global "True")) (Global rhs)

                    claim =
                        equality "True"

                    body =
                        App (Lam QMany "x" (Var 0) (Var 0))
                            (App (App (Global "Refl") (Global "Bool")) (Global "True"))

                    proof value =
                        Let "P" (Sort LProp) value body

                    check =
                        K.checkTheorem K.emptyEnv name claim
                in
                case ( check (proof claim), check (proof (equality "False")), check body ) of
                    ( Ok after, Err (TypeMismatch _), Err (UnboundVar 0) ) ->
                        Expect.all
                            [ \_ -> K.lookupTheorem name after |> Expect.equal (Just claim)
                            , \_ ->
                                K.declarations after
                                    |> Expect.equal (K.declarations K.emptyEnv ++ [ K.Theorem name claim (proof claim) ])
                            ]
                            ()

                    ( Err reason, _, _ ) ->
                        Expect.fail (K.errorToString reason)

                    _ ->
                        Expect.fail "The changed definition must mismatch and the missing binder must leave index 0 free"
        , test "only proof arguments make f x and f y definitionally equal" <|
            \_ ->
                let
                    nat =
                        Global "Nat"

                    equality ty x y =
                        App (App (App (Global "Eq") ty) x) y

                    f index =
                        App (Var 2) (Var index)

                    check domain =
                        let
                            bind constructor body =
                                constructor QMany "f" (Pi QMany "_" domain nat)
                                    (constructor QMany "x" domain (constructor QMany "y" domain body))
                        in
                        K.checkTheorem K.emptyEnv "pointwise"
                            (bind Pi (equality nat (f 1) (f 0)))
                            (bind Lam (App (App (Global "Refl") nat) (f 1)))

                    proposition =
                        equality (Global "Bool") (Global "True") (Global "True")
                in
                case ( check proposition, check nat, check (Sort LProp) ) of
                    ( Ok _, Err (TypeMismatch _), Err (TypeMismatch _) ) ->
                        Expect.pass

                    ( Err reason, _, _ ) ->
                        Expect.fail (K.errorToString reason)

                    _ ->
                        Expect.fail "Refl (f x) cannot identify f x with f y at arbitrary data or proposition arguments"
        , test "Refl resolves at the exact universe without inserting a raw instance" <|
            \_ ->
                let
                    result =
                        App (App (App (Global "$u:Eq:1") (Var 1)) (Var 0)) (Var 0)

                    claim =
                        Pi QZero "A" (Sort (LType 1)) (Pi QZero "x" (Var 0) result)

                    check key =
                        K.checkTheorem K.emptyEnv "reflexivity" claim (Global key)
                in
                case ( check "$u:Refl:1", check "$u:Refl:2", check "$u:Refl:0" ) of
                    ( Ok after, Err (TypeMismatch _), Err (UnknownGlobal "$u:Refl:0") ) ->
                        Expect.all
                            [ \_ -> K.lookupCtor "$u:Refl:1" after |> Maybe.map .indName |> Expect.equal (Just "$u:Eq:1")
                            , \_ -> K.lookupTheorem "$u:Refl:1" after |> Expect.equal Nothing
                            , \_ ->
                                K.declarations after
                                    |> Expect.equal
                                        (K.declarations K.emptyEnv
                                            ++ [ K.Theorem "reflexivity" claim (Global "$u:Refl:1") ]
                                        )
                            ]
                            ()

                    ( Err reason, _, _ ) ->
                        Expect.fail (K.errorToString reason)

                    _ ->
                        Expect.fail "Expected a level mismatch and rejection of the noncanonical zero instance"
        , test "a theorem about a universe instance can be reused only after registration at that level" <|
            \_ ->
                let
                    claim n =
                        Pi QZero "A" (Sort (LType n))
                            (Pi QZero "x" (Var 0)
                                (App (App (App (Global ("$u:Eq:" ++ String.fromInt n)) (Var 1)) (Var 0)) (Var 0))
                            )

                    reuse env n =
                        K.checkTheorem env "again" (claim n) (Global "reflexivity")

                    wrapped n =
                        App (Lam QMany "P" (Sort LProp) (Var 0)) (claim n)

                    converted env n =
                        K.checkTheorem env "converted" (wrapped n) (Global "again")
                in
                case K.checkTheorem K.emptyEnv "reflexivity" (claim 1) (Global "$u:Refl:1") of
                    Err reason ->
                        Expect.fail (K.errorToString reason)

                    Ok before ->
                        case ( reuse before 1, reuse K.emptyEnv 1, reuse before 2 ) of
                            ( Ok after, Err (UnknownGlobal "reflexivity"), Err (TypeMismatch _) ) ->
                                Expect.all
                                    [ \_ -> K.lookupTheorem "reflexivity" after |> Expect.equal (Just (claim 1))
                                    , \_ -> K.lookupTheorem "again" after |> Expect.equal (Just (claim 1))
                                    , \_ -> K.lookupTheorem "again" before |> Expect.equal Nothing
                                    , \_ -> K.lookupTheorem "$u:Eq:1" after |> Expect.equal Nothing
                                    , \_ -> K.lookupTheorem "$u:Refl:1" after |> Expect.equal Nothing
                                    , \_ ->
                                        case ( converted after 1, converted after 2 ) of
                                            ( Ok last, Err (TypeMismatch _) ) ->
                                                Expect.all
                                                    [ \_ -> K.lookupTheorem "converted" last |> Expect.equal (Just (wrapped 1))
                                                    , \_ -> K.lookupTheorem "again" last |> Expect.equal (Just (claim 1))
                                                    , \_ ->
                                                        K.declarations last
                                                            |> Expect.equal
                                                                (K.declarations after
                                                                    ++ [ K.Theorem "converted" (wrapped 1) (Global "again") ]
                                                                )
                                                    ]
                                                    ()

                                            ( Err reason, _ ) ->
                                                Expect.fail (K.errorToString reason)

                                            _ ->
                                                Expect.fail "Beta reduction cannot change the instance level"
                                    , \_ ->
                                        K.declarations after
                                            |> Expect.equal
                                                (K.declarations K.emptyEnv
                                                    ++ [ K.Theorem "reflexivity" (claim 1) (Global "$u:Refl:1")
                                                       , K.Theorem "again" (claim 1) (Global "reflexivity")
                                                       ]
                                                )
                                    ]
                                    ()

                            ( Err reason, _, _ ) ->
                                Expect.fail (K.errorToString reason)

                            _ ->
                                Expect.fail "The second declaration must use an earlier theorem at its checked level"
        , test "an earlier monomorphic theorem proves its stored statement in the original environment" <|
            \_ ->
                let
                    claim =
                        Global "TrueProp"

                    extend env =
                        K.checkTheorem env "reuse" claim (Global "prior")
                in
                case K.checkTheorem K.emptyEnv "prior" claim (Global "Triv") of
                    Err reason ->
                        Expect.fail (K.errorToString reason)

                    Ok before ->
                        case ( extend before, extend K.emptyEnv, K.checkTheorem before "reuse" (Global "Empty") (Global "prior") ) of
                            ( Ok after, Err (UnknownGlobal "prior"), Err (TypeMismatch _) ) ->
                                Expect.all
                                    [ \_ -> K.lookupTheorem "prior" after |> Expect.equal (Just claim)
                                    , \_ -> K.lookupTheorem "reuse" before |> Expect.equal Nothing
                                    , \_ -> K.lookupTheorem "reuse" after |> Expect.equal (Just claim)
                                    , \_ ->
                                        K.declarations after
                                            |> Expect.equal (K.declarations before ++ [ K.Theorem "reuse" claim (Global "prior") ])
                                    ]
                                    ()

                            ( Err reason, _, _ ) ->
                                Expect.fail (K.errorToString reason)

                            _ ->
                                Expect.fail "The original theorem must exist and its statement must match"
        , test "a theorem uses the original alias only when its definition is transparent" <|
            \_ ->
                let
                    alias transparent =
                        { name = "AliasP", ty = Sort LProp, body = Global "TrueProp", transparent = transparent }

                    claim =
                        Global "AliasP"

                    proof =
                        Global "Triv"

                    check env =
                        K.checkTheorem env "viaAlias" claim proof

                    run initial transparent =
                        K.checkDef initial (alias transparent)
                            |> Result.andThen (\env -> Result.map (Tuple.pair env) (check env))
                in
                case K.initEnv of
                    Err reason ->
                        Expect.fail (K.errorToString reason)

                    Ok initial ->
                        case ( run initial True, K.checkDef initial (alias False) ) of
                            ( Ok ( prior, after ), Ok hidden ) ->
                                Expect.all
                                    [ \_ -> K.lookupTheorem "viaAlias" prior |> Expect.equal Nothing
                                    , \_ -> K.lookupTheorem "viaAlias" after |> Expect.equal (Just claim)
                                    , \_ -> K.lookupDef "AliasP" after |> Expect.equal (Just (alias True))
                                    , \_ -> K.lookupDef "AliasP" hidden |> Expect.equal (Just (alias False))
                                    , \_ ->
                                        K.declarations after
                                            |> Expect.equal
                                                (K.declarations initial
                                                    ++ [ K.Definition (alias True), K.Theorem "viaAlias" claim proof ]
                                                )
                                    , \_ ->
                                        case check hidden of
                                            Err (TypeMismatch _) ->
                                                Expect.pass

                                            Err reason ->
                                                Expect.fail (K.errorToString reason)

                                            Ok _ ->
                                                Expect.fail "An opaque alias was unfolded"
                                    ]
                                    ()

                            ( Err reason, _ ) ->
                                Expect.fail (K.errorToString reason)

                            ( _, Err reason ) ->
                                Expect.fail (K.errorToString reason)
        , test "deep global exposure spends one unit per visible link and stops at an opaque definition" <|
            \_ ->
                let
                    name i =
                        if i < 0 then
                            "TrueProp"

                        else
                            "A" ++ String.fromInt i

                    chain hidden =
                        List.foldl
                            (\i ->
                                Result.andThen
                                    (\env ->
                                        K.checkDef env
                                            { name = name i
                                            , ty = Sort LProp
                                            , body = Global (name (i - 1))
                                            , transparent = i /= hidden
                                            }
                                    )
                            )
                            K.initEnv
                            (List.range 0 8191)

                    top =
                        name 8191

                    expose env fuel =
                        K.whnf fuel env (VNeutral (NGlobal top))

                    prove env =
                        K.checkTheorem env "chainProof" (Global top) (Global "Triv")
                in
                case ( chain -1, chain 4096 ) of
                    ( Ok visible, Ok hidden ) ->
                        Expect.all
                            [ \_ -> expose visible 8192 |> Expect.equal (Err OutOfFuel)
                            , \_ -> expose visible 8193 |> Expect.equal (Ok ( VInd "TrueProp" [], 1 ))
                            , \_ -> expose hidden 4095 |> Expect.equal (Err OutOfFuel)
                            , \_ -> expose hidden 4097 |> Expect.equal (Ok ( VNeutral (NGlobal (name 4096)), 2 ))
                            , \_ -> prove visible |> Result.map (K.lookupTheorem "chainProof") |> Expect.equal (Ok (Just (Global top)))
                            , \_ ->
                                case prove hidden of
                                    Err (TypeMismatch _) ->
                                        Expect.pass

                                    _ ->
                                        Expect.fail "A hidden link must block conversion to TrueProp"
                            ]
                            ()

                    ( Err reason, _ ) ->
                        Expect.fail (K.errorToString reason)

                    ( _, Err reason ) ->
                        Expect.fail (K.errorToString reason)
        , fuzz2 (Fuzz.list Fuzz.asciiString) (Fuzz.list (Fuzz.intRange 0 64)) "recursive fields keep their indices in order" <|
            \names variables ->
                let
                    family =
                        { vecDecl | params = List.map (\name -> ( QZero, name, Sort (LType 0) )) names }

                    args =
                        List.map (\i -> App (Global "Succ") (Var i)) variables

                    apply head =
                        List.foldl (\arg fn -> App fn arg) head args

                    field =
                        apply (Global family.name)

                    classify =
                        K.isDirectRecArgWithParams family
                in
                Expect.equal
                    ( ( Global family.name, args ), Just (List.drop (List.length names) args), [ Nothing, Nothing ] )
                    ( K.unrollApp field, classify field, [ classify (apply (Global "Other")), classify (apply (Var 0)) ] )
        , fuzz2 (Fuzz.intRange 0 9) Fuzz.bool "only transparent definitions consume fuel for unfolding" <|
            \fuel transparent ->
                let
                    name =
                        "identityNat"

                    nat =
                        Global "Nat"

                    definition =
                        { name = name
                        , ty = Pi QMany "x" nat nat
                        , body = Lam QMany "x" nat (Var 0)
                        , transparent = transparent
                        }

                    zero =
                        VCtor "Zero" []

                    expected =
                        if fuel <= 1 then
                            Err OutOfFuel

                        else if not transparent then
                            Ok ( VNeutral (NApp (NGlobal name) zero), fuel - 1 )

                        else if fuel <= 4 then
                            Err OutOfFuel

                        else
                            Ok ( zero, fuel - 4 )
                in
                K.checkDef K.emptyEnv definition
                    |> Result.andThen
                        (\env ->
                            K.eval env [] (App (Global name) (Global "Zero"))
                                |> Result.andThen (K.whnf fuel env)
                        )
                    |> Expect.equal expected
        , test "evaluation opens the saved environment and reports the first failed child" <|
            \_ ->
                let
                    nat =
                        Global "Nat"

                    saved =
                        Let "kept" nat (App (Global "Succ") (Global "Zero"))
                            (App (Lam QMany "x" nat (Var 1)) (Global "Zero"))
                in
                [ nat, saved, App (Var 1) (Var 2), QuotLift nat (Var 3) nat (Var 4) (Var 5) (Var 6) ]
                    |> List.map (K.eval K.emptyEnv [])
                    |> Expect.equal
                        [ Ok (VInd "Nat" [])
                        , Ok (VCtor "Succ" [ VCtor "Zero" [] ])
                        , Err (UnboundVar 1)
                        , Err (UnboundVar 3)
                        ]
        , test "deep requests and neutral spines use explicit stacks and keep their budgets" <|
            \_ ->
                let
                    depth =
                        12000

                    nested =
                        List.foldl (\_ body -> Let "x" (Global "Nat") (Global "Zero") body)
                            (Var 0)
                            (List.range 1 depth)

                    neutral =
                        List.foldl (\_ fn -> NApp fn (VCtor "Zero" []))
                            (NGlobal "unknown")
                            (List.range 1 depth)

                    remaining fuel =
                        K.whnf fuel K.emptyEnv (VNeutral neutral) |> Result.map Tuple.second
                in
                Expect.equal
                    ( Ok (VCtor "Zero" []), Ok 1, Err OutOfFuel )
                    ( K.eval K.emptyEnv [] nested, remaining (depth + 1), remaining depth )
        , test "readback traverses deep neutral spines and opens every binder in both modes" <|
            \_ ->
                let
                    depth =
                        8192

                    prop =
                        Sort LProp

                    scope =
                        [ ( "outer", QMany, prop ) ]

                    nest wrap base =
                        List.foldl (\_ body -> wrap body) base (List.range 1 depth)

                    under constructor =
                        nest (constructor QMany "a" prop) (Var depth)

                    readBack term =
                        ( K.exposeInCtx K.defaultFuel K.emptyEnv scope term == Ok term
                        , K.normalizeInCtx K.defaultFuel K.emptyEnv scope term == Ok term
                        )
                in
                List.map readBack
                    [ nest (\fn -> App fn prop) (Var 0)
                    , under Lam
                    , under Pi
                    ]
                    |> Expect.equal (List.repeat 3 ( True, True ))
        , test "readback restores the pre-binder budget only when preserving globals" <|
            \_ ->
                let
                    prop =
                        Sort LProp

                    scope =
                        [ ( "outer", QMany, prop ) ]

                    child =
                        List.foldl (\_ body -> Lam QMany "a" prop body) (Var 7) (List.range 1 7)

                    siblings =
                        QuotType child child

                    boundary read fuel =
                        List.map (\n -> read n K.emptyEnv scope siblings) [ fuel - 1, fuel, fuel + 1 ]
                in
                -- The siblings share a path budget in exposeInCtx. Normalizing
                -- the first sibling also consumes the second sibling's fuel.
                [ boundary K.exposeInCtx 26, boundary K.normalizeInCtx 62 ]
                    |> Expect.equal (List.repeat 2 [ Err OutOfFuel, Ok siblings, Ok siblings ])
        , test "Vec GADT passes checkInductive" <|
            \_ ->
                K.checkInductive K.emptyEnv vecDecl
                    |> Result.map (\env -> K.lookupInd "Vec" env /= Nothing)
                    |> Expect.equal (Ok True)
        , test "safeHead on Vec (Succ n) typechecks with zero axioms" <|
            \_ ->
                K.checkInductive K.emptyEnv vecDecl
                    |> Result.andThen (\env -> K.checkDef env noConfusionNatDef)
                    |> Result.andThen (\env -> K.checkDef env safeHeadDef)
                    |> Result.map (\env -> K.lookupDef "safeHead" env /= Nothing)
                    |> Expect.equal (Ok True)
        , test "append and appendAssoc theorem pass independent kernel verification" <|
            \_ ->
                K.checkDef K.emptyEnv appendDef
                    |> Result.andThen (\env -> K.checkTheorem env "appendAssoc" appendAssocTy appendAssocProof)
                    |> Result.map (\env -> List.any (\( n, _ ) -> n == "appendAssoc") (K.listTheorems env))
                    |> Expect.equal (Ok True)
        ]


adversarialSoundnessTests : Test
adversarialSoundnessTests =
    describe "Adversarial soundness rejections"
        [ test "REJECTS negative datatype Knot (Roll (Knot a -> a))" <|
            \_ ->
                let
                    knotDecl : K.IndDecl
                    knotDecl =
                        { name = "Knot"
                        , params = [ ( QZero, "a", Sort (LType 0) ) ]
                        , indices = []
                        , resultLevel = LType 0
                        , ctors =
                            [ { name = "Roll"
                              , args = [ ( QMany, "f", Pi QMany "_" (App (Global "Knot") (Var 0)) (Var 1) ) ]
                              , indexArgs = []
                              }
                            ]
                        }
                in
                K.checkInductive K.emptyEnv knotDecl
                    |> Expect.equal (Err (NonPositiveOccurrence "Knot" "Roll"))
        , test "REJECTS disguised negative datatype Negative via Contra" <|
            \_ ->
                let
                    contraDecl : K.IndDecl
                    contraDecl =
                        { name = "Contra"
                        , params = [ ( QZero, "a", Sort (LType 0) ) ]
                        , indices = []
                        , resultLevel = LType 0
                        , ctors =
                            [ { name = "MkContra"
                              , args = [ ( QMany, "f", Pi QMany "_" (Var 0) (Global "Empty") ) ]
                              , indexArgs = []
                              }
                            ]
                        }

                    negDecl : K.IndDecl
                    negDecl =
                        { name = "Negative"
                        , params = []
                        , indices = []
                        , resultLevel = LType 0
                        , ctors =
                            [ { name = "Wrap"
                              , args = [ ( QMany, "c", App (Global "Contra") (Global "Negative") ) ]
                              , indexArgs = []
                              }
                            ]
                        }
                in
                K.checkInductive K.emptyEnv contraDecl
                    |> Result.andThen (\env -> K.checkInductive env negDecl)
                    |> Expect.equal (Err (NonPositiveOccurrence "Negative" "Wrap"))
        , test "REJECTS Hurkens universe collapse (U : Type 0 with Pack : Type 0 -> U)" <|
            \_ ->
                let
                    uDecl : K.IndDecl
                    uDecl =
                        { name = "U"
                        , params = []
                        , indices = []
                        , resultLevel = LType 0
                        , ctors =
                            [ { name = "Pack"
                              , args = [ ( QMany, "t", Sort (LType 0) ) ]
                              , indexArgs = []
                              }
                            ]
                        }
                in
                K.checkInductive K.emptyEnv uDecl
                    |> Expect.equal (Err (ConstructorUniverseTooLarge "U" "Pack"))
        , test "REJECTS large elimination from Prop inductive Secret into Bool" <|
            \_ ->
                let
                    secretDecl : K.IndDecl
                    secretDecl =
                        { name = "Secret"
                        , params = []
                        , indices = []
                        , resultLevel = LProp
                        , ctors =
                            [ { name = "PackSecret"
                              , args = [ ( QMany, "b", Global "Bool" ) ]
                              , indexArgs = []
                              }
                            ]
                        }

                    readDef : K.DefDecl
                    readDef =
                        { name = "readSecret"
                        , ty = Pi QMany "s" (Global "Secret") (Global "Bool")
                        , body =
                            Lam QMany "s" (Global "Secret")
                                (Rec
                                    { indName = "Secret"
                                    , motiveLevel = LType 0
                                    , params = []
                                    , motive = Lam QMany "_" (Global "Secret") (Global "Bool")
                                    , minors = [ Lam QMany "b" (Global "Bool") (Var 0) ]
                                    , indices = []
                                    , major = Var 0
                                    }
                                )
                        , transparent = True
                        }
                in
                K.checkInductive K.emptyEnv secretDecl
                    |> Result.andThen (\env -> K.checkDef env readDef)
                    |> Expect.equal (Err (LargeEliminationForbidden "Secret"))
        , test "REJECTS QZero variable escaping into computational position" <|
            \_ ->
                let
                    badDef : K.DefDecl
                    badDef =
                        { name = "leakErased"
                        , ty = Pi QZero "n" (Global "Nat") (Global "Nat")
                        , body = Lam QZero "n" (Global "Nat") (Var 0)
                        , transparent = True
                        }
                in
                K.checkDef K.emptyEnv badDef
                    |> Expect.equal (Err (ErasedVarUsedInComputational "n"))
        , test "REJECTS equating Vec a Zero with Vec a (Succ Zero) despite QZero index" <|
            \_ ->
                let
                    badDef : K.DefDecl
                    badDef =
                        { name = "badVec"
                        , ty = Pi QZero "a" (Sort (LType 0)) (App (App (Global "Vec") (Var 0)) (App (Global "Succ") (Global "Zero")))
                        , body = Lam QZero "a" (Sort (LType 0)) (App (Global "VNil") (Var 0))
                        , transparent = True
                        }
                in
                K.checkInductive K.emptyEnv vecDecl
                    |> Result.andThen (\env -> K.checkDef env badDef)
                    |> Result.toMaybe
                    |> Expect.equal Nothing
        , test "REJECTS equating distinct propositions Empty and TrueProp" <|
            \_ ->
                let
                    -- Attempt to prove Empty using Triv : TrueProp
                    badThm =
                        K.checkTheorem K.emptyEnv "forgedFalse" (Global "Empty") (Global "Triv")
                in
                badThm
                    |> Result.toMaybe
                    |> Expect.equal Nothing
        ]



-- ====== FIXTURES ======


vecDecl : K.IndDecl
vecDecl =
    { name = "Vec"
    , params = [ ( QZero, "a", Sort (LType 0) ) ]
    , indices = [ ( QZero, "n", Global "Nat" ) ]
    , resultLevel = LType 0
    , ctors =
        [ { name = "VNil"
          , args = []
          , indexArgs = [ Global "Zero" ]
          }
        , { name = "VCons"
          , args =
                [ ( QZero, "n", Global "Nat" )
                , ( QMany, "h", Var 1 )
                , ( QMany, "t", App (App (Global "Vec") (Var 2)) (Var 1) )
                ]
          , indexArgs = [ App (Global "Succ") (Var 2) ]
          }
        ]
    }


{-| `noConfusionNat : (0 n : Nat) -> (0 h : Eq Nat Zero (Succ n)) -> Empty`
Constructed purely via `Nat.rec` + `Eq.rec` with zero axioms.
-}
noConfusionNatDef : K.DefDecl
noConfusionNatDef =
    let
        isZero : Term -> Term
        isZero m =
            Rec
                { indName = "Nat"
                , motiveLevel = LType 0
                , params = []
                , motive = Lam QMany "_" (Global "Nat") (Sort LProp)
                , minors =
                    [ Global "TrueProp"
                    , Lam QMany "_" (Global "Nat") (Lam QMany "_" (Sort LProp) (Global "Empty"))
                    ]
                , indices = []
                , major = m
                }
    in
    { name = "noConfusionNat"
    , ty =
        Pi QZero "n" (Global "Nat")
            (Pi QZero "h" (App (App (App (Global "Eq") (Global "Nat")) (Global "Zero")) (App (Global "Succ") (Var 0)))
                (Global "Empty")
            )
    , body =
        Lam QZero "n" (Global "Nat")
            (Lam QZero "h" (App (App (App (Global "Eq") (Global "Nat")) (Global "Zero")) (App (Global "Succ") (Var 0)))
                (Rec
                    { indName = "Eq"
                    , motiveLevel = LProp
                    , params = [ Global "Nat", Global "Zero" ]
                    , motive =
                        Lam QZero "y" (Global "Nat")
                            (Lam QZero "_" (App (App (App (Global "Eq") (Global "Nat")) (Global "Zero")) (Var 0))
                                (isZero (Var 1))
                            )
                    , minors = [ Global "Triv" ]
                    , indices = [ App (Global "Succ") (Var 1) ]
                    , major = Var 0
                    }
                )
            )
    , transparent = True
    }


{-| `safeHead : (0 a : Type 0) -> (0 n : Nat) -> Vec a (Succ n) -> a`
Uses convoy motive + `noConfusionNat` + `Empty.rec` (ZERO axioms!).
-}
safeHeadDef : K.DefDecl
safeHeadDef =
    { name = "safeHead"
    , ty =
        Pi QZero "a" (Sort (LType 0))
            (Pi QZero "n" (Global "Nat")
                (Pi QMany "v" (App (App (Global "Vec") (Var 1)) (App (Global "Succ") (Var 0)))
                    (Var 2)
                )
            )
    , body =
        Lam QZero "a" (Sort (LType 0))
            (Lam QZero "n" (Global "Nat")
                (Lam QMany "v" (App (App (Global "Vec") (Var 1)) (App (Global "Succ") (Var 0)))
                    -- Apply convoy recursor to (n, Refl Nat (Succ n))
                    (App
                        (App
                            (Rec
                                { indName = "Vec"
                                , motiveLevel = LType 0
                                , params = [ Var 2 ]
                                , motive =
                                    Lam QZero "m" (Global "Nat")
                                        (Lam QMany "_" (App (App (Global "Vec") (Var 3)) (Var 0))
                                            (Pi QZero "k" (Global "Nat")
                                                (Pi QZero "h" (App (App (App (Global "Eq") (Global "Nat")) (Var 2)) (App (Global "Succ") (Var 0)))
                                                    (Var 6)
                                                )
                                            )
                                        )
                                , minors =
                                    [ -- VNil branch: m = Zero, h : Eq Nat Zero (Succ k) -> Empty.rec
                                      Lam QZero "k" (Global "Nat")
                                        (Lam QZero "h" (App (App (App (Global "Eq") (Global "Nat")) (Global "Zero")) (App (Global "Succ") (Var 0)))
                                            (Rec
                                                { indName = "Empty"
                                                , motiveLevel = LType 0
                                                , params = []
                                                , motive = Lam QZero "_" (Global "Empty") (Var 5)
                                                , minors = []
                                                , indices = []
                                                , major = App (App (Global "noConfusionNat") (Var 1)) (Var 0)
                                                }
                                            )
                                        )
                                    , -- VCons branch: (0 m : Nat) (head : a) (tail : Vec a m) (ih) (0 k : Nat) (0 h) -> head
                                      Lam QZero "m" (Global "Nat")
                                        (Lam QMany "head" (Var 3)
                                            (Lam QMany "tail" (App (App (Global "Vec") (Var 4)) (Var 1))
                                                (Lam QMany "ih"
                                                    (Pi QZero "k" (Global "Nat")
                                                        (Pi QZero "h" (App (App (App (Global "Eq") (Global "Nat")) (Var 3)) (App (Global "Succ") (Var 0)))
                                                            (Var 7)
                                                        )
                                                    )
                                                    (Lam QZero "k" (Global "Nat")
                                                        (Lam QZero "h" (App (App (App (Global "Eq") (Global "Nat")) (App (Global "Succ") (Var 4))) (App (Global "Succ") (Var 0)))
                                                            (Var 4)
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    ]
                                , indices = [ App (Global "Succ") (Var 1) ]
                                , major = Var 0
                                }
                            )
                            (Var 1)
                        )
                        (App (App (Global "Refl") (Global "Nat")) (App (Global "Succ") (Var 1)))
                    )
                )
            )
    , transparent = True
    }


appendDef : K.DefDecl
appendDef =
    { name = "append"
    , ty =
        Pi QZero "a" (Sort (LType 0))
            (Pi QMany "xs" (App (Global "List") (Var 0))
                (Pi QMany "ys" (App (Global "List") (Var 1))
                    (App (Global "List") (Var 2))
                )
            )
    , body =
        Lam QZero "a" (Sort (LType 0))
            (Lam QMany "xs" (App (Global "List") (Var 0))
                (Lam QMany "ys" (App (Global "List") (Var 1))
                    (Rec
                        { indName = "List"
                        , motiveLevel = LType 0
                        , params = [ Var 2 ]
                        , motive = Lam QMany "_" (App (Global "List") (Var 2)) (App (Global "List") (Var 3))
                        , minors =
                            [ Var 0
                            , Lam QMany "h" (Var 2)
                                (Lam QMany "t" (App (Global "List") (Var 3))
                                    (Lam QMany "ih" (App (Global "List") (Var 4))
                                        (App (App (App (Global "Cons") (Var 5)) (Var 2)) (Var 0))
                                    )
                                )
                            ]
                        , indices = []
                        , major = Var 1
                        }
                    )
                )
            )
    , transparent = True
    }


appendApp : Term -> Term -> Term -> Term
appendApp a xs ys =
    App (App (App (Global "append") a) xs) ys


appendAssocTy : Term
appendAssocTy =
    Pi QZero "a" (Sort (LType 0))
        (Pi QMany "xs" (App (Global "List") (Var 0))
            (Pi QMany "ys" (App (Global "List") (Var 1))
                (Pi QMany "zs" (App (Global "List") (Var 2))
                    (App
                        (App
                            (App (Global "Eq") (App (Global "List") (Var 3)))
                            (appendApp (Var 3) (appendApp (Var 3) (Var 2) (Var 1)) (Var 0))
                        )
                        (appendApp (Var 3) (Var 2) (appendApp (Var 3) (Var 1) (Var 0)))
                    )
                )
            )
        )


appendAssocProof : Term
appendAssocProof =
    Lam QZero "a" (Sort (LType 0))
        (Lam QMany "xs" (App (Global "List") (Var 0))
            (Lam QMany "ys" (App (Global "List") (Var 1))
                (Lam QMany "zs" (App (Global "List") (Var 2))
                    (Rec
                        { indName = "List"
                        , motiveLevel = LProp
                        , params = [ Var 3 ]
                        , motive =
                            Lam QMany "l" (App (Global "List") (Var 3))
                                (App
                                    (App
                                        (App (Global "Eq") (App (Global "List") (Var 4)))
                                        (appendApp (Var 4) (appendApp (Var 4) (Var 0) (Var 2)) (Var 1))
                                    )
                                    (appendApp (Var 4) (Var 0) (appendApp (Var 4) (Var 2) (Var 1)))
                                )
                        , minors =
                            [ -- Nil case: Refl (List a) (append a ys zs)
                              App (App (Global "Refl") (App (Global "List") (Var 3))) (appendApp (Var 3) (Var 1) (Var 0))
                            , -- Cons h t ih case: Eq.rec on ih with motive (\y _ -> Eq (Cons h (append (append t ys) zs)) (Cons h y))
                              Lam QMany "h" (Var 3)
                                (Lam QMany "t" (App (Global "List") (Var 4))
                                    (Lam QMany "ih"
                                        (App
                                            (App
                                                (App (Global "Eq") (App (Global "List") (Var 5)))
                                                (appendApp (Var 5) (appendApp (Var 5) (Var 0) (Var 3)) (Var 2))
                                            )
                                            (appendApp (Var 5) (Var 0) (appendApp (Var 5) (Var 3) (Var 2)))
                                        )
                                        (Rec
                                            { indName = "Eq"
                                            , motiveLevel = LProp
                                            , params =
                                                [ App (Global "List") (Var 6)
                                                , appendApp (Var 6) (appendApp (Var 6) (Var 1) (Var 4)) (Var 3)
                                                ]
                                            , motive =
                                                Lam QZero "y" (App (Global "List") (Var 6))
                                                    (Lam QZero "_"
                                                        (App
                                                            (App
                                                                (App (Global "Eq") (App (Global "List") (Var 7)))
                                                                (appendApp (Var 7) (appendApp (Var 7) (Var 2) (Var 5)) (Var 4))
                                                            )
                                                            (Var 0)
                                                        )
                                                        (App
                                                            (App
                                                                (App (Global "Eq") (App (Global "List") (Var 8)))
                                                                (App (App (App (Global "Cons") (Var 8)) (Var 4)) (appendApp (Var 8) (appendApp (Var 8) (Var 3) (Var 6)) (Var 5)))
                                                            )
                                                            (App (App (App (Global "Cons") (Var 8)) (Var 4)) (Var 1))
                                                        )
                                                    )
                                            , minors =
                                                [ App
                                                    (App (Global "Refl") (App (Global "List") (Var 6)))
                                                    (App (App (App (Global "Cons") (Var 6)) (Var 2)) (appendApp (Var 6) (appendApp (Var 6) (Var 1) (Var 4)) (Var 3)))
                                                ]
                                            , indices = [ appendApp (Var 6) (Var 1) (appendApp (Var 6) (Var 4) (Var 3)) ]
                                            , major = Var 0
                                            }
                                        )
                                    )
                                )
                            ]
                        , indices = []
                        , major = Var 2
                        }
                    )
                )
            )
        )
