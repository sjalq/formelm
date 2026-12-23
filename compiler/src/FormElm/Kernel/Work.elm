module FormElm.Kernel.Work exposing (Deferred, Instruction(..), Resume, Run, State(..), next)

{-| A request saves one continuation. A tail call needs no new frame.
Continuing a computation defers a step that needs no child. An error
discards the entire stack.
-}

import FormElm.Kernel.Context exposing (Value)
import FormElm.Kernel.Error exposing (KernelError)


type alias Run input =
    Int -> input -> Result KernelError ( Value, Int )


type Instruction input
    = Child Int input (Value -> Int -> Instruction input)
    | Enter Int input
    | Continue (() -> Instruction input)
    | Return (Result KernelError ( Value, Int ))


type alias Deferred input =
    () -> Instruction input


type alias Resume input =
    Value -> Int -> Instruction input


type State input
    = Pending (List (Resume input)) (Instruction input)
    | Finished (Result KernelError ( Value, Int ))


next : (Int -> input -> Instruction input) -> List (Resume input) -> Instruction input -> State input
next dispatch rest current =
    case current of
        Enter fuel input ->
            Pending rest (dispatch fuel input)

        Child fuel input resume ->
            Pending (resume :: rest) (dispatch fuel input)

        Continue resume ->
            Pending rest (resume ())

        Return result ->
            case result of
                Err reason ->
                    Finished (Err reason)

                Ok ( value, left ) ->
                    case rest of
                        [] ->
                            Finished result

                        resume :: remaining ->
                            Pending remaining (resume value left)
