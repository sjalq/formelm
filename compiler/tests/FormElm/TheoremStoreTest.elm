module FormElm.TheoremStoreTest exposing (suite)

import Dict
import Expect
import FormElm.Elab as Elab
import FormElm.Facts as Facts
import FormElm.Kernel as K
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.NameIndex as Index
import FormElm.Kernel.NameTable as Table
import FormElm.Kernel.Term exposing (Quantity(..), Term(..))
import Fuzz
import Test exposing (Test, describe, fuzz, test)


suite : Test
suite =
    describe "Theorem store"
        [ fuzz (Fuzz.list Fuzz.string) "lookup and enumeration agree with Dict after repeated writes" <|
            \names ->
                let
                    entries =
                        List.indexedMap (\i name -> ( name, i )) (names ++ List.reverse names)

                    expected =
                        Dict.toList (Dict.fromList entries)

                    compare route =
                        let
                            table =
                                List.foldl (\( key, value ) -> Table.insert route key value) Table.Empty entries
                        in
                        Expect.equal
                            ( expected, List.map (Tuple.second >> Just) expected )
                            ( Index.toList table, List.map (\( key, _ ) -> Table.get route key table) expected )
                in
                Expect.all [ \_ -> compare Index.route, \_ -> compare (always []) ] ()
        , test "collisions and prefix paths retain the newest value and earlier snapshots" <|
            \_ ->
                let
                    route name =
                        if name == "β" then
                            [ False ]

                        else
                            []

                    before =
                        Table.Empty
                            |> Table.insert route "z" 1
                            |> Table.insert route "β" 2
                            |> Table.insert route "a" 3

                    after =
                        Table.insert route "z" 4 before
                in
                Expect.equal
                    ( [ ( "a", 3 ), ( "z", 1 ), ( "β", 2 ) ], [ ( "a", 3 ), ( "z", 4 ), ( "β", 2 ) ] )
                    ( Index.toList before, Index.toList after )
        , test "equally applicable facts are offered in key order after reverse insertion" <|
            \_ ->
                let
                    claim =
                        Global "TrueProp"

                    add name env =
                        K.checkTheorem env name claim (Global "Triv")

                    context =
                        Elab.emptyElabCtx

                    scope =
                        context.names

                    visible =
                        { scope | values = Dict.fromList [ ( "z", Ok "zFact" ), ( "a", Ok "aFact" ) ] }
                in
                case add "zFact" K.emptyEnv |> Result.andThen (add "aFact") of
                    Ok env ->
                        Facts.evidence (Facts.earlier env { context | names = visible }) claim
                            |> List.filter (\( term, _ ) -> term == Global "aFact" || term == Global "zFact")
                            |> Expect.equal [ ( Global "aFact", claim ), ( Global "zFact", claim ) ]

                    Err why ->
                        Expect.fail (K.errorToString why)
        , test "joint signatures are visible to bodies and only successful groups publish" <|
            \_ ->
                let
                    nat =
                        Global "Nat"

                    goal =
                        Pi QMany "n" nat (Global "TrueProp")

                    call key =
                        Lam QMany "n" nat (App (Global key) (Var 0))

                    first =
                        ( "first", goal, call "second" )

                    second =
                        ( "second", goal, Lam QMany "n" nat (Global "Triv") )

                    group end =
                        K.checkJointTheorems K.emptyEnv [ first, end ]
                in
                case ( group second, group ( "second", goal, call "first" ) ) of
                    ( Ok env, Err (InvalidDescent _) ) ->
                        Expect.all
                            [ \_ -> Expect.equal Nothing (K.lookupTheorem "first" K.emptyEnv)
                            , \_ -> Expect.equal Nothing (K.lookupTheorem "second" K.emptyEnv)
                            , \_ -> Expect.equal (Just goal) (K.lookupTheorem "first" env)
                            , \_ -> Expect.equal (Just goal) (K.lookupTheorem "second" env)
                            , \_ ->
                                K.listTheorems env
                                    |> List.filter (\( name, _ ) -> name == "first" || name == "second")
                                    |> Expect.equal [ ( "first", goal ), ( "second", goal ) ]
                            , \_ ->
                                case K.checkTheorem env "first" goal (Global "second") of
                                    Err (DuplicateGlobal "first") ->
                                        Expect.pass

                                    _ ->
                                        Expect.fail "Expected the published name to be occupied."
                            ]
                            ()

                    ( Err why, _ ) ->
                        Expect.fail (K.errorToString why)

                    _ ->
                        Expect.fail "Expected a cycle without descent to fail."
        ]
