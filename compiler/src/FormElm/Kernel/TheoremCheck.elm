module FormElm.Kernel.TheoremCheck exposing (Namespace, Store, Writes, assemble, check, checks, has, occupied, services)

{-| Kernel.checkTheorem uses the same original environment for inference,
evaluation and checking. Namespace lookups include the unspecialized
theorem type. Keep the actual writes visible to the registration proofs.
-}

import FormElm.Kernel.Checking as Checking
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Registration as Registration exposing (State)
import FormElm.Kernel.SchemeWrite as Scheme
import FormElm.Kernel.Scope as Scope
import FormElm.Kernel.Term exposing (Term)


type alias Namespace i o c d t =
    { inductive : String -> i -> Bool
    , opaque : String -> o -> Bool
    , constructor : String -> c -> Bool
    , definition : String -> d -> Bool
    , raw : String -> t -> Maybe Term
    , protected : String -> Bool
    }


type alias Writes b t u h =
    { declare : b -> String -> Term -> Term -> Result String b
    , insert : String -> Term -> t -> t
    , uses : u -> Term -> Bool
    , mark : String -> u -> u
    , theorem : String -> Term -> Term -> h
    }


type alias Store b t u h uses =
    { scheme : Scheme.Services b uses
    , insert : String -> Term -> t -> t
    , mark : String -> u -> u
    , theorem : String -> Term -> Term -> h
    }


assemble : Store b t u h uses -> (u -> Term -> Bool) -> Writes b t u h
assemble store depends =
    { declare = Scheme.declare store.scheme
    , insert = store.insert
    , uses = depends
    , mark = store.mark
    , theorem = store.theorem
    }


occupied : Namespace i o c d t -> State i o c d g b t u h -> String -> Bool
occupied names env key =
    names.inductive key env.inductives
        || names.opaque key env.opaques
        || names.constructor key env.ctors
        || names.definition key env.defs


has : Namespace i o c d t -> String -> State i o c d g b t u h -> Bool
has names key env =
    if occupied names env key then
        True

    else
        case names.raw key env.theorems of
            Just _ ->
                True

            Nothing ->
                False


checks : (env -> Checking.Services usage) -> Registration.Checks env usage
checks resolve =
    { inferSort = \env -> Checking.sort (resolve env)
    , eval = \env -> (resolve env).evaluate
    , checkIn = \env -> Checking.check (resolve env) 0
    }


services :
    Namespace i o c d t
    -> Writes b t u h
    -> (State i o c d g b t u h -> Checking.Services usage)
    -> Registration.Services (State i o c d g b t u h) b t u h usage
services names writes resolve =
    { reserved = names.protected
    , hasGlobal = has names
    , checks = checks resolve
    , declare = writes.declare
    , insert = writes.insert
    , uses = writes.uses
    , mark = writes.mark
    , theorem = writes.theorem
    }


{-| Check the original syntax before returning the new state. Failed
registration retains its original diagnostic. Local facts with open
hypotheses use Registration.proposition directly.
-}
check :
    Namespace i o c d t
    -> Writes b t u h
    -> (State i o c d g b t u h -> Checking.Services usage)
    -> State i o c d g b t u h
    -> String
    -> Term
    -> Term
    -> Result KernelError (State i o c d g b t u h)
check names writes resolve env name claim proof =
    case Registration.register (services names writes resolve) env name claim proof of
        Err reason ->
            Err reason

        Ok after ->
            if Scope.outside 0 claim || Scope.outside 0 proof then
                Err (TypeMismatch "The theorem statement and proof must be closed.")

            else
                Ok after
