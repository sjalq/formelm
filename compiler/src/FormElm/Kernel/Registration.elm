module FormElm.Kernel.Registration exposing (Checks, Services, State, proposition, register)

{-| The record inside VerifiedEnv. Keep the tables abstract so the
decision can be lifted without lifting Dict, Set or the kernel itself.
Only the kernel can wrap the result in a VerifiedEnv.
-}

import FormElm.CoreRules exposing (CheckMode(..))
import FormElm.Kernel.Context exposing (Ctx, Value, emptyCtx)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Term exposing (Level(..), Term)


type alias State inds opaque ctors defs guards bounds table users entry =
    { proofFuel : Int
    , inductives : inds
    , opaques : opaque
    , ctors : ctors
    , defs : defs
    , bounds : bounds
    , guards : guards
    , theorems : table
    , quotientUsers : users
    , history : List entry
    }


type alias Checks env usage =
    { inferSort : env -> Ctx -> Term -> Result KernelError Level
    , eval : env -> List Value -> Term -> Result KernelError Value
    , checkIn : env -> Ctx -> CheckMode -> Term -> Value -> Result KernelError usage
    }


type alias Services env bounds table users entry usage =
    { reserved : String -> Bool
    , hasGlobal : String -> env -> Bool
    , checks : Checks env usage
    , declare : bounds -> String -> Term -> Term -> Result String bounds
    , insert : String -> Term -> table -> table
    , uses : users -> Term -> Bool
    , mark : String -> users -> users
    , theorem : String -> Term -> Term -> entry
    }


{-| Also used for facts in a local context and mutually recursive proofs.
Only the expected value is evaluated here. Keep the original syntax for
the scheme, the opaque type and replay.
-}
proposition : Checks env usage -> env -> Ctx -> String -> Term -> Term -> Result KernelError ()
proposition checks env ctx name claim proof =
    case checks.inferSort env ctx claim of
        Err reason ->
            Err reason

        Ok LProp ->
            case checks.eval env ctx.envVals claim of
                Err reason ->
                    Err reason

                Ok expected ->
                    case checks.checkIn env ctx ErasedMode proof expected of
                        Err reason ->
                            Err reason

                        Ok _ ->
                            Ok ()

        Ok _ ->
            Err (TheoremMustBeProp name)


register :
    Services (State inds opaque ctors defs guards bounds table users entry) bounds table users entry usage
    -> State inds opaque ctors defs guards bounds table users entry
    -> String
    -> Term
    -> Term
    -> Result KernelError (State inds opaque ctors defs guards bounds table users entry)
register svc env name claim proof =
    if svc.reserved name || svc.hasGlobal name env then
        Err (DuplicateGlobal name)

    else
        case proposition svc.checks env emptyCtx name claim proof of
            Err reason ->
                Err reason

            Ok () ->
                case svc.declare env.bounds name claim proof of
                    Err message ->
                        Err (ExpectedSort message)

                    Ok bounds ->
                        Ok
                            { env
                                | bounds = bounds
                                , theorems = svc.insert name claim env.theorems
                                , history = svc.theorem name claim proof :: env.history
                                , quotientUsers =
                                    if svc.uses env.quotientUsers claim || svc.uses env.quotientUsers proof then
                                        svc.mark name env.quotientUsers

                                    else
                                        env.quotientUsers
                            }
