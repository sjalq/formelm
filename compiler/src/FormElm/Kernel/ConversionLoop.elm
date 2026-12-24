module FormElm.Kernel.ConversionLoop exposing (advance, compare, convert, execute, finish, run)

import FormElm.Kernel.Context exposing (Ctx)
import FormElm.Kernel.ConversionDispatch exposing (Request(..), Run, Services, typed)
import FormElm.Kernel.ConversionPlan exposing (issue)
import FormElm.Kernel.ConversionSpine exposing (Compare, Convert)
import FormElm.Kernel.ConversionWork exposing (Instruction, Issue, Reply, Resume, State(..), next)
import FormElm.Kernel.Driver exposing (drive)
import FormElm.Kernel.Error exposing (KernelError(..))


advance : Issue -> State -> Maybe State
advance dispatch state =
    case state of
        Finished _ ->
            Nothing

        Pending rest instruction ->
            Just (next dispatch rest instruction)


finish : State -> Reply
finish state =
    case state of
        Finished reply ->
            reply

        Pending _ _ ->
            Err OutOfFuel


run : List Resume -> Instruction -> Reply
run rest instruction =
    finish (drive (advance issue) (Pending rest instruction))


execute : Run
execute request =
    run [] (issue request)


compare : Services -> Ctx -> Compare
compare services ctx fuel left right =
    execute (Request services ctx fuel left right)


convert : Services -> Ctx -> Convert
convert services ctx =
    typed services execute ctx
