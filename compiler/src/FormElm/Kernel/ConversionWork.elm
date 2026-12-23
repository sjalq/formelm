module FormElm.Kernel.ConversionWork exposing
    ( Deferred
    , Instruction(..)
    , Issue
    , Reply
    , Resume
    , State(..)
    , after
    , next
    , onSuccess
    , recover
    , retry
    , wait
    )

{-| Only comparison returns unit. A frame receives the complete reply
so a neutral mismatch can retry at the nearest choice point. A normal
frame merely passes an error to the next outer frame.
-}

import FormElm.Kernel.ConversionDispatch exposing (Request)
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.RecursorHead exposing (mismatch)


type alias Reply =
    Result KernelError ()


type Instruction
    = Return Reply
    | Enter Request
    | Wait Instruction (Reply -> Instruction)
    | Delay (() -> Instruction)


type alias Issue =
    Request -> Instruction


type alias Deferred =
    () -> Instruction


type alias Resume =
    Reply -> Instruction


type State
    = Pending (List Resume) Instruction
    | Finished Reply


next : Issue -> List Resume -> Instruction -> State
next issue rest current =
    case current of
        Enter request ->
            Pending rest (issue request)

        Wait first resume ->
            Pending (resume :: rest) first

        Delay resume ->
            Pending rest (resume ())

        Return reply ->
            case rest of
                [] ->
                    Finished reply

                resume :: remaining ->
                    Pending remaining (resume reply)


{-| An immediate answer needs no stack frame. Recursive branches
always enter a request or delay before another recursive call.
-}
wait : Resume -> Instruction -> Instruction
wait resume first =
    case first of
        Return reply ->
            resume reply

        _ ->
            Wait first resume


after : Deferred -> Instruction -> Instruction
after resume first =
    wait (onSuccess resume) first


onSuccess : Deferred -> Reply -> Instruction
onSuccess resume reply =
    case reply of
        Ok () ->
            resume ()

        Err reason ->
            Return (Err reason)


retry : Deferred -> Instruction -> Instruction
retry resume first =
    wait (recover resume) first


recover : Deferred -> Reply -> Instruction
recover resume reply =
    case reply of
        Ok () ->
            Return (Ok ())

        Err reason ->
            if mismatch reason then
                resume ()

            else
                Return (Err reason)
