module FormElm.Kernel.ConversionLoop exposing (compare, convert, execute, run)

import FormElm.Kernel.Context exposing (Ctx)
import FormElm.Kernel.ConversionDispatch exposing (Request(..), Run, Services, typed)
import FormElm.Kernel.ConversionPlan exposing (issue)
import FormElm.Kernel.ConversionSpine exposing (Compare, Convert)
import FormElm.Kernel.ConversionWork exposing (Instruction, Reply, Resume, State(..), next)


run : List Resume -> Instruction -> Reply
run rest instruction =
    case next issue rest instruction of
        Finished reply ->
            reply

        Pending stack current ->
            run stack current


execute : Run
execute request =
    run [] (issue request)


compare : Services -> Ctx -> Compare
compare services ctx fuel left right =
    execute (Request services ctx fuel left right)


convert : Services -> Ctx -> Convert
convert services ctx =
    typed services execute ctx
