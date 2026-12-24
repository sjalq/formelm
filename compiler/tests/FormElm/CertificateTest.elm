module FormElm.CertificateTest exposing (suite)

import Compiler.Json.Encode as E
import Expect
import Fuzz
import Test exposing (Test, describe, fuzz, test)


suite : Test
suite =
    let
        fields =
            [ ( "format", E.string "a\"b" ), ( "modules", E.array [] ) ]

        entry text =
            E.array [ E.string "theorem", E.string text, E.object [ ( "type", E.string text ) ], E.null ]

        same header values =
            E.encodeObjectWithList header "declarations" entry values
                |> Expect.equal
                    (E.encodeUgly (E.object (header ++ [ ( "declarations", E.list entry values ) ])))
    in
    describe "Certificate encoding"
        [ fuzz (Fuzz.list Fuzz.string) "print every declaration in order with the original escaping" <|
            same fields
        , test "an empty header, empty history and control characters retain the compact layout" <|
            \_ ->
                Expect.all
                    [ \_ -> same [] []
                    , \_ -> same fields []
                    , \_ -> same [] [ "", "\"\\\r\t\n\u{0000}", "λ", "🍏" ]
                    , \_ -> same fields (List.map String.fromInt (List.range 1 8192))
                    ]
                    ()
        ]
