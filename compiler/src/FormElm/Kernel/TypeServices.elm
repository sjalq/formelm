module FormElm.Kernel.TypeServices exposing (callbacks)

{-| Neutral inference uses the local context for head exposure. Its
global lookup, codomain evaluation and motive applications all use the
same evaluator and constructor resolution as ordinary terms.
-}

import FormElm.Kernel.Application as Application
import FormElm.Kernel.BinderConversion as BinderConversion
import FormElm.Kernel.Context exposing (Ctx)
import FormElm.Kernel.ExecutionLoop as ExecutionLoop
import FormElm.Kernel.Executor as Executor exposing (Global, Resolve)
import FormElm.Kernel.GlobalType as GlobalType
import FormElm.Kernel.NeutralType as NeutralType
import FormElm.Kernel.Spine as Spine
import FormElm.Kernel.Unfold exposing (Expose)


callbacks : Global -> Resolve -> GlobalType.Lookup -> (Ctx -> Expose) -> Ctx -> NeutralType.Callbacks
callbacks global resolve lookup expose ctx =
    let
        evaluate =
            Executor.term ExecutionLoop.run global resolve
    in
    { global = GlobalType.infer lookup evaluate
    , applyType = \arg state -> BinderConversion.argument (expose ctx) (Application.openClosure evaluate) state arg
    , applyMany = Spine.applyMany (Application.apply evaluate)
    }
