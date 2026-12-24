module FormElm.Kernel.ProductionServices exposing (Operations, conversion, expose, heads, inferNeutral)

{-| Keep the same evaluator and constructor lookup for every callback
of conversion. The environment supplies names, guards and the two
decisions that never return a fuel balance.
-}

import FormElm.Kernel.Application as Application
import FormElm.Kernel.Context exposing (Ctx, Neutral, Value)
import FormElm.Kernel.ConversionDispatch as Dispatch
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.ExecutionLoop as ExecutionLoop
import FormElm.Kernel.Executor as Executor exposing (Global, Resolve)
import FormElm.Kernel.Exposure as Exposure
import FormElm.Kernel.GlobalType as GlobalType exposing (Lookup)
import FormElm.Kernel.NeutralType as NeutralType
import FormElm.Kernel.RecursorHead as Recursor
import FormElm.Kernel.Term exposing (Level, Term)
import FormElm.Kernel.TypeServices as TypeServices
import FormElm.Kernel.Unfold exposing (Expose)


type alias Operations =
    { definition : String -> Maybe ( Bool, Term )
    , guards : String -> Maybe (List Int)
    , equality : String -> Bool
    , compare : Ctx -> Recursor.Convert
    , classify : Ctx -> Int -> Value -> Result KernelError Bool
    , isProp : String -> Bool
    , describe : Level -> String
    }


heads : Global -> Resolve -> Operations -> Ctx -> Exposure.Services
heads global resolve ops ctx =
    let
        evaluate =
            Executor.term ExecutionLoop.run global resolve
    in
    { definition = ops.definition
    , guards = ops.guards
    , equality = ops.equality
    , evaluate = evaluate
    , open = Application.openClosure evaluate
    , apply = Application.apply evaluate
    , reduce = Executor.call ExecutionLoop.run global resolve
    , compare = ops.compare ctx
    }


expose : Global -> Resolve -> Operations -> Ctx -> Expose
expose global resolve ops ctx =
    Exposure.expose (heads global resolve ops ctx)


inferNeutral : Global -> Resolve -> Lookup -> Operations -> Ctx -> Int -> Neutral -> Result KernelError ( Value, Int )
inferNeutral global resolve lookup ops ctx =
    NeutralType.infer
        (TypeServices.callbacks global resolve lookup (expose global resolve ops) ctx)
        ctx


conversion : Global -> Resolve -> Lookup -> Operations -> Dispatch.Services
conversion global resolve lookup ops =
    let
        evaluate =
            Executor.term ExecutionLoop.run global resolve
    in
    { expose = expose global resolve ops
    , inferNeutral = inferNeutral global resolve lookup ops
    , inferGlobal = GlobalType.infer lookup evaluate
    , open = Application.openClosure evaluate
    , apply = Application.apply evaluate
    , classify = ops.classify
    , describe = ops.describe
    , isProp = ops.isProp
    }
