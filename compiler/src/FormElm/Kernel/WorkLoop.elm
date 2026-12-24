module FormElm.Kernel.WorkLoop exposing (advance, execute, finish, run)

import FormElm.Kernel.Driver exposing (drive)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Work exposing (Instruction, Run, State(..), next)


advance : (Int -> input -> Instruction input output) -> State input output -> Maybe (State input output)
advance dispatch state =
    case state of
        Finished _ ->
            Nothing

        Pending rest request ->
            Just (next dispatch rest request)


finish : State input output -> Result KernelError ( output, Int )
finish state =
    case state of
        Finished result ->
            result

        Pending _ _ ->
            Err OutOfFuel


run : (Int -> input -> Instruction input output) -> State input output -> Result KernelError ( output, Int )
run dispatch state =
    finish (drive (advance dispatch) state)


execute : (Int -> input -> Instruction input output) -> Run input output
execute dispatch fuel job =
    run dispatch (Pending [] (dispatch fuel job))
