module FormElm.Kernel.Context exposing
    ( Closure(..)
    , Ctx
    , CtxEntry
    , Neutral(..)
    , Value(..)
    , emptyCtx
    , extendCtx
    , reverseIndex
    )

{-| Evaluation stores free variables as levels, counted from the outermost
binder. Terms address the same entries by indices, counted from the newest
binder. A let-bound entry carries its value instead of a fresh neutral.
-}

import FormElm.CoreRules as Rules
import FormElm.Kernel.Term as Term exposing (Level, Quantity, Term)


type Value
    = VSort Level
    | VPi Quantity String Value Closure
    | VLam Quantity String Value Closure
    | VCtor String (List Value)
    | VInd String (List Value)
    | VQuotType Value Value
    | VQuotMk Value Value Value
    | VNeutral Neutral


type Closure
    = Closure (List Value) Term


type Neutral
    = NVar Int
    | NGlobal String
    | NApp Neutral Value
    | NRec
        { indName : String
        , motiveLevel : Level
        , params : List Value
        , motive : Value
        , minors : List Value
        , indices : List Value
        , major : Neutral
        }
    | NQuotLift
        { a : Value
        , r : Value
        , b : Value
        , f : Value
        , h : Value
        , q : Neutral
        }
    | NQuotSound
        { a : Value
        , r : Value
        , x : Value
        , y : Value
        , rxy : Value
        }


type alias CtxEntry =
    { name : String
    , qty : Quantity
    , ty : Value
    , defVal : Maybe Value
    }


type alias Ctx =
    { depth : Int
    , entries : List CtxEntry
    , envVals : List Value
    }


emptyCtx : Ctx
emptyCtx =
    { depth = 0
    , entries = []
    , envVals = []
    }


extendCtx : String -> Quantity -> Value -> Maybe Value -> Ctx -> Ctx
extendCtx name qty ty maybeVal ctx =
    let
        v =
            case maybeVal of
                Just val ->
                    val

                Nothing ->
                    VNeutral (NVar ctx.depth)
    in
    { depth = Term.depthUnder ctx.depth
    , entries = Rules.ctxExtend { name = name, qty = qty, ty = ty, defVal = maybeVal } ctx.entries
    , envVals = Rules.ctxExtend v ctx.envVals
    }


{-| Both directions use the same reflection. Check bounds before the
subtractions so an invalid position never wraps into a valid one.
-}
reverseIndex : Int -> Int -> Int
reverseIndex depth position =
    if position < 0 || position >= depth then
        -1

    else
        depth - position - 1
