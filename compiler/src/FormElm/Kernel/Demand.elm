module FormElm.Kernel.Demand exposing (matchesArgument)

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Term exposing (Term(..))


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
