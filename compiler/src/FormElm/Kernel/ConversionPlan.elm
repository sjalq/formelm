module FormElm.Kernel.ConversionPlan exposing
    ( advance
    , argument
    , bodies
    , call
    , compareOne
    , head
    , issue
    , lambda
    , list
    , major
    , minors
    , named
    , neutral
    , openAt
    , opened
    , paid
    , quotient
    , recursor
    , slow
    , spine
    , typed
    , walk
    )

{-| A comparison can suspend at a recursive call. No descent into
another value, a neutral function or the rest of a spine consumes
the JavaScript call stack. Only a failed neutral comparison can
request another comparison of both weak heads.
-}

import FormElm.Kernel.BinderConversion as Binder
import FormElm.Kernel.Context exposing (Closure, Ctx, Neutral(..), Value(..), extendCtx)
import FormElm.Kernel.ConversionDispatch as Direct exposing (Request(..), Services)
import FormElm.Kernel.ConversionWork exposing (Instruction(..), after, retry)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.HeadConversion as Head
import FormElm.Kernel.Quotation exposing (Stuck)
import FormElm.Kernel.Term exposing (Level(..), Quantity)
import FormElm.Kernel.Unfold exposing (Expose)


call : Services -> Ctx -> Int -> Value -> Value -> Instruction
call services ctx fuel x y =
    Enter (Request services ctx fuel x y)


typed : Services -> Ctx -> Int -> Value -> Value -> Value -> Instruction
typed services ctx fuel expected x y =
    if fuel <= 0 then
        Return (Err OutOfFuel)

    else
        case services.classify ctx fuel expected of
            Err reason ->
                Return (Err reason)

            Ok True ->
                Return (Ok ())

            Ok False ->
                call services ctx fuel x y


list : Services -> Ctx -> Int -> List Value -> List Value -> Instruction
list services ctx fuel xs ys =
    walk (compareOne services ctx) xs ys fuel


compareOne : Services -> Ctx -> Int -> Value -> Value -> (Int -> Instruction) -> Instruction
compareOne services ctx fuel x y resume =
    call services ctx fuel x y |> after (\_ -> paid fuel resume)


paid : Int -> (Int -> Instruction) -> Instruction
paid fuel resume =
    if fuel <= 0 then
        Return (Err OutOfFuel)

    else
        resume (fuel - 1)


spine : Services -> Ctx -> Int -> String -> List Value -> List Value -> Instruction
spine services ctx fuel global xs ys =
    case services.inferGlobal fuel global of
        Err reason ->
            Return (Err reason)

        Ok current ->
            walk (advance services ctx global) xs ys current


advance : Services -> Ctx -> String -> ( Value, Int ) -> Value -> Value -> (( Value, Int ) -> Instruction) -> Instruction
advance services ctx global ( ty, fuel ) x y resume =
    case services.expose ctx fuel ty of
        Err reason ->
            Return (Err reason)

        Ok ( fn, remaining ) ->
            case fn of
                VPi _ _ domain codomain ->
                    typed services ctx remaining domain x y
                        |> after (\_ -> openAt services remaining codomain x resume)

                _ ->
                    Return (Err (ExpectedPi ("too many arguments to " ++ global)))


openAt : Services -> Int -> Closure -> Value -> (( Value, Int ) -> Instruction) -> Instruction
openAt services remaining codomain x resume =
    case services.open remaining codomain x of
        Err reason ->
            Return (Err reason)

        Ok current ->
            resume current


walk :
    (state -> Value -> Value -> (state -> Instruction) -> Instruction)
    -> List Value
    -> List Value
    -> state
    -> Instruction
walk visit xs ys current =
    case xs of
        [] ->
            case ys of
                [] ->
                    Return (Ok ())

                _ ->
                    Return (Err (TypeMismatch "argument list length mismatch"))

        x :: xr ->
            case ys of
                [] ->
                    Return (Err (TypeMismatch "argument list length mismatch"))

                y :: yr ->
                    visit current x y (\next -> Delay (\_ -> walk visit xr yr next))


opened : Services -> Ctx -> Int -> Quantity -> String -> Value -> Closure -> Expose -> Instruction
opened services ctx fuel q name domain body right =
    let
        fresh =
            VNeutral (NVar ctx.depth)
    in
    case services.open fuel body fresh of
        Err reason ->
            Return (Err reason)

        Ok ( first, remaining ) ->
            case right remaining fresh of
                Err reason ->
                    Return (Err reason)

                Ok ( second, left ) ->
                    call services (extendCtx name q domain Nothing ctx) left first second


bodies : Services -> Ctx -> Int -> Quantity -> String -> Value -> Closure -> Value -> Expose -> Instruction
bodies services ctx fuel q name domain body target right =
    call services ctx fuel domain target
        |> after (\_ -> opened services ctx fuel q name domain body right)


lambda : Services -> Ctx -> Int -> Quantity -> String -> Value -> Closure -> Value -> Instruction
lambda services ctx fuel q name domain body other =
    case Binder.function (Direct.binders services Direct.run ctx) fuel other of
        Err reason ->
            Return (Err reason)

        Ok ( otherQty, target, available ) ->
            if otherQty /= q then
                Return (Err (QuantityMismatch ("Lambda binder quantity mismatch on '" ++ name ++ "'")))

            else
                bodies services
                    ctx
                    available
                    q
                    name
                    domain
                    body
                    target
                    (\remaining fresh -> services.apply remaining other fresh)


argument : Services -> Ctx -> Int -> Neutral -> Value -> Value -> Instruction
argument services ctx fuel fn x y =
    case services.inferNeutral ctx fuel fn of
        Err reason ->
            Return (Err reason)

        Ok ( ty, available ) ->
            case services.expose ctx available ty of
                Err reason ->
                    Return (Err reason)

                Ok ( headType, remaining ) ->
                    case headType of
                        VPi _ _ domain _ ->
                            typed services ctx remaining domain x y

                        _ ->
                            Return (Err (ExpectedPi "neutral application on non-Pi"))


major : Services -> String -> (() -> Instruction) -> Instruction
major services name later =
    if services.isProp name then
        Return (Ok ())

    else
        Delay later


minors : Services -> Ctx -> Int -> Stuck -> Stuck -> Instruction
minors services ctx fuel r s =
    if r.motiveLevel == LProp then
        Return (Ok ())

    else
        list services ctx fuel r.minors s.minors


recursor : Services -> Ctx -> Int -> Stuck -> Stuck -> Instruction -> Instruction
recursor services ctx fuel r s first =
    first
        |> after (\_ -> spine services ctx fuel r.indName (r.params ++ r.indices) (s.params ++ s.indices))
        |> after (\_ -> call services ctx fuel r.motive s.motive)
        |> after (\_ -> minors services ctx fuel r s)


neutral : Services -> Ctx -> Int -> Neutral -> Neutral -> Instruction
neutral services ctx fuel first second =
    if fuel <= 0 then
        Return (Err OutOfFuel)

    else
        case first of
            NVar x ->
                case second of
                    NVar y ->
                        if x == y then
                            Return (Ok ())

                        else
                            Return (Err (TypeMismatch "neutral variable mismatch"))

                    _ ->
                        Return (Err (TypeMismatch "neutral mismatch"))

            NGlobal x ->
                case second of
                    NGlobal y ->
                        if x == y then
                            Return (Ok ())

                        else
                            Return (Err (TypeMismatch ("global mismatch: " ++ x ++ " vs " ++ y)))

                    _ ->
                        Return (Err (TypeMismatch "neutral mismatch"))

            NApp f x ->
                case second of
                    NApp g y ->
                        Delay (\_ -> neutral services ctx (fuel - 1) f g)
                            |> after (\_ -> argument services ctx (fuel - 1) f x y)

                    _ ->
                        Return (Err (TypeMismatch "neutral mismatch"))

            NRec r ->
                case second of
                    NRec s ->
                        if r.indName /= s.indName || r.motiveLevel /= s.motiveLevel then
                            Return (Err (TypeMismatch "recursor head mismatch"))

                        else
                            recursor services
                                ctx
                                (fuel - 1)
                                r
                                s
                                (major services r.indName (\_ -> neutral services ctx (fuel - 1) r.major s.major))

                    _ ->
                        Return (Err (TypeMismatch "neutral mismatch"))

            NQuotLift x ->
                case second of
                    NQuotLift y ->
                        call services ctx (fuel - 1) x.a y.a
                            |> after (\_ -> call services ctx (fuel - 1) x.r y.r)
                            |> after (\_ -> call services ctx (fuel - 1) x.b y.b)
                            |> after (\_ -> call services ctx (fuel - 1) x.f y.f)
                            |> after (\_ -> Delay (\_ -> neutral services ctx (fuel - 1) x.q y.q))

                    _ ->
                        Return (Err (TypeMismatch "neutral mismatch"))

            NQuotSound x ->
                case second of
                    NQuotSound y ->
                        call services ctx (fuel - 1) x.a y.a
                            |> after (\_ -> call services ctx (fuel - 1) x.r y.r)
                            |> after (\_ -> call services ctx (fuel - 1) x.x y.x)
                            |> after (\_ -> call services ctx (fuel - 1) x.y y.y)

                    _ ->
                        Return (Err (TypeMismatch "neutral mismatch"))


named : Services -> Ctx -> String -> Int -> String -> List Value -> String -> List Value -> Instruction
named services ctx kind fuel name xs other ys =
    if name == other && List.length xs == List.length ys then
        spine services ctx fuel name xs ys

    else
        Return (Err (TypeMismatch (kind ++ " mismatch: " ++ name ++ " vs " ++ other)))


quotient : Services -> Ctx -> Int -> Value -> Value -> Value -> Value -> Instruction
quotient services ctx fuel a r b s =
    call services ctx fuel a b |> after (\_ -> call services ctx fuel r s)


head : Services -> Ctx -> Int -> Value -> Value -> Instruction
head services ctx fuel left right =
    if fuel <= 0 then
        Return (Err OutOfFuel)

    else
        case ( left, right ) of
            ( VSort x, VSort y ) ->
                Return (Head.sorts services.describe x y)

            ( VPi q name domain body, VPi otherQ _ target rhs ) ->
                if q /= otherQ then
                    Return (Err (QuantityMismatch ("Pi binder quantity mismatch on '" ++ name ++ "'")))

                else
                    bodies services
                        ctx
                        (fuel - 1)
                        q
                        name
                        domain
                        body
                        target
                        (\remaining fresh -> services.open remaining rhs fresh)

            ( VLam q name domain body, other ) ->
                lambda services ctx (fuel - 1) q name domain body other

            ( other, VLam q name domain body ) ->
                lambda services ctx (fuel - 1) q name domain body other

            ( VInd name xs, VInd other ys ) ->
                named services ctx "inductive" (fuel - 1) name xs other ys

            ( VCtor name xs, VCtor other ys ) ->
                named services ctx "constructor" (fuel - 1) name xs other ys

            ( VQuotType a r, VQuotType b s ) ->
                quotient services ctx (fuel - 1) a r b s

            ( VQuotMk a r x, VQuotMk b s y ) ->
                quotient services ctx (fuel - 1) a r b s
                    |> after (\_ -> typed services ctx (fuel - 1) a x y)

            ( VNeutral x, VNeutral y ) ->
                neutral services ctx (fuel - 1) x y

            _ ->
                Return (Err (TypeMismatch "values are not definitionally equal"))


slow : Services -> Ctx -> Int -> Value -> Value -> Instruction
slow services ctx available left right =
    case services.expose ctx available left of
        Err reason ->
            Return (Err reason)

        Ok ( first, remaining ) ->
            case services.expose ctx remaining right of
                Err reason ->
                    Return (Err reason)

                Ok ( second, final ) ->
                    head services ctx final first second


issue : Request -> Instruction
issue (Request services ctx fuel left right) =
    if fuel <= 0 then
        Return (Err OutOfFuel)

    else
        case ( left, right ) of
            ( VNeutral x, VNeutral y ) ->
                neutral services ctx (fuel - 1) x y
                    |> retry (\_ -> slow services ctx (fuel - 1) left right)

            _ ->
                slow services ctx (fuel - 1) left right
