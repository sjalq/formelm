module FormElm.Kernel.Work exposing (Deferred, Instruction(..), Resume, Run, State(..), next)

{-| A request saves one continuation. A tail call needs no new frame.
Continuing a computation defers a step that needs no child. An error
discards the entire stack.
-}

import FormElm.Kernel.Error exposing (KernelError)


type alias Run input output =
    Int -> input -> Result KernelError ( output, Int )


type Instruction input output
    = Child Int input (output -> Int -> Instruction input output)
    | Enter Int input
    | Continue (() -> Instruction input output)
    | Return (Result KernelError ( output, Int ))


type alias Deferred input output =
    () -> Instruction input output


type alias Resume input output =
    output -> Int -> Instruction input output


type State input output
    = Pending (List (Resume input output)) (Instruction input output)
    | Finished (Result KernelError ( output, Int ))


next : (Int -> input -> Instruction input output) -> List (Resume input output) -> Instruction input output -> State input output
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
