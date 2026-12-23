module FormElm.Kernel.ConversionDispatch exposing
    ( Request(..)
    , Run
    , Services
    , at
    , binders
    , compare
    , convert
    , heads
    , neutrals
    , run
    , spine
    , step
    , stop
    , typed
    )

{-| All recursive comparisons re-enter through one request. Typed
comparison may use its full budget on fallback. Spines can also pass
their full budget on. Keep both inside the current step so the only
new requests come after a debit by their enclosing comparison.
-}

import FormElm.Kernel.BinderConversion as Binder
import FormElm.Kernel.Context exposing (Ctx, Neutral, Value, extendCtx)
import FormElm.Kernel.Conversion as Conversion
import FormElm.Kernel.ConversionSpine as Spine exposing (Compare, Convert, Infer, Open)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.HeadConversion as Head
import FormElm.Kernel.Irrelevance as Irrelevance
import FormElm.Kernel.Iteration as Iteration
import FormElm.Kernel.NeutralConversion as NeutralConversion
import FormElm.Kernel.Term exposing (Level)
import FormElm.Kernel.Unfold exposing (Expose)


type alias Services =
    { expose : Ctx -> Expose
    , inferNeutral : Ctx -> Int -> Neutral -> Result KernelError ( Value, Int )
    , inferGlobal : Infer
    , open : Open
    , apply : Int -> Value -> Value -> Result KernelError ( Value, Int )
    , isProp : String -> Bool
    , classify : Ctx -> Int -> Value -> Result KernelError Bool
    , describe : Level -> String
    }


type Request
    = Request Services Ctx Int Value Value


type alias Run =
    Request -> Result KernelError ()


compare : Services -> Ctx -> Compare
compare services ctx fuel x y =
    at run services ctx fuel x y


convert : Services -> Ctx -> Convert
convert services ctx fuel ty x y =
    typed services run ctx fuel ty x y


{-| Share the iteration across starting comparisons. Each request
carries the same services and its own context, fuel and two values.
-}
run : Run
run =
    Iteration.close step stop


stop : Run
stop _ =
    Err OutOfFuel


step : Run -> Run
step recurse (Request services ctx fuel left right) =
    let
        callbacks =
            heads services recurse ctx
    in
    Conversion.compare callbacks.neutral
        (services.expose ctx)
        (Head.convert callbacks)
        fuel
        left
        right


at : Run -> Services -> Ctx -> Compare
at recur services ctx fuel left right =
    recur (Request services ctx fuel left right)


typed : Services -> Run -> Ctx -> Convert
typed services recur ctx =
    Irrelevance.convert (services.classify ctx) (at recur services ctx)


spine : Services -> Run -> Ctx -> Int -> String -> List Value -> List Value -> Result KernelError ()
spine services recur ctx =
    Spine.spine services.inferGlobal (services.expose ctx) (typed services recur ctx) services.open


neutrals : Services -> Run -> Ctx -> NeutralConversion.Callbacks
neutrals services recur ctx =
    { inferNeutral = services.inferNeutral ctx
    , expose = services.expose ctx
    , convert = typed services recur ctx
    , compare = at recur services ctx
    , spine = spine services recur ctx
    , list = Spine.list (at recur services ctx)
    , isProp = services.isProp
    }


binders : Services -> Run -> Ctx -> Binder.Callbacks
binders services recur ctx =
    { compare = at recur services ctx
    , under = \name q dom -> at recur services (extendCtx name q dom Nothing ctx)
    , open = services.open
    , apply = services.apply
    , inferNeutral = services.inferNeutral ctx
    , expose = services.expose ctx
    , inferGlobal = services.inferGlobal
    , depth = ctx.depth
    }


heads : Services -> Run -> Ctx -> Head.Callbacks
heads services recur ctx =
    { binder = binders services recur ctx
    , typed = typed services recur ctx
    , spine = spine services recur ctx
    , neutral = NeutralConversion.convert (neutrals services recur ctx)
    , describe = services.describe
    }
