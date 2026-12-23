module FormElm.Kernel.ValueQuotation exposing (Open, Under, binder, quote, spine)

{-| The caller has paid for the head. Quoting a binder first reads
its domain, then opens the closure at the fresh level. The body is
read in the extended context with the remaining budget.
-}

import FormElm.Kernel.Context exposing (Closure, Neutral(..), Value(..))
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.NeutralQuotation exposing (withArgument)
import FormElm.Kernel.Quotation exposing (Quote, quoteList)
import FormElm.Kernel.Term exposing (Quantity, Term(..))


type alias Open =
    Int -> Closure -> Value -> Result KernelError ( Value, Int )


type alias Under =
    String -> Quantity -> Value -> Quote Value


quote : Quote Value -> Open -> Under -> Quote Neutral -> Int -> Quote Value
quote read open under neutral depth fuel value =
    case value of
        VSort level ->
            Ok ( Sort level, fuel )

        VPi q name domain codomain ->
            binder read open under depth fuel Pi q name domain codomain

        VLam q name domain body ->
            binder read open under depth fuel Lam q name domain body

        VInd name args ->
            spine read fuel name args

        VCtor name args ->
            spine read fuel name args

        VQuotType a r ->
            Ok ( QuotType, fuel )
                |> withArgument read a
                |> withArgument read r

        VQuotMk a r x ->
            Ok ( QuotMk, fuel )
                |> withArgument read a
                |> withArgument read r
                |> withArgument read x

        VNeutral neu ->
            neutral fuel neu


binder :
    Quote Value
    -> Open
    -> Under
    -> Int
    -> Int
    -> (Quantity -> String -> Term -> Term -> Term)
    -> Quantity
    -> String
    -> Value
    -> Closure
    -> Result KernelError ( Term, Int )
binder read open under depth fuel build q name domain closure =
    read fuel domain
        |> Result.andThen
            (\( annotation, available ) ->
                open available closure (VNeutral (NVar depth))
                    |> Result.andThen
                        (\( body, left ) ->
                            under name q domain left body
                                |> Result.map (\( term, remaining ) -> ( build q name annotation term, remaining ))
                        )
            )


spine : Quote Value -> Int -> String -> List Value -> Result KernelError ( Term, Int )
spine read fuel name args =
    quoteList read fuel args
        |> Result.map (\( terms, left ) -> ( List.foldl (\x fn -> App fn x) (Global name) terms, left ))
