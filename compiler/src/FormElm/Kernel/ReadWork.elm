module FormElm.Kernel.ReadWork exposing (Input, Plan, binder, collect, done, head, issue, neutral, read, recursor, spine, stuck, value)

{-| Schedule quotation on the same explicit stack as evaluation. Each
frame waits for one term and the remaining budget. A preserved value
restores the caller's budget, as does a recursive visit to a stuck neutral.
-}

import FormElm.Kernel.Context exposing (Closure, Ctx, Neutral(..), Value(..), extendCtx)
import FormElm.Kernel.Error exposing (KernelError(..))
import FormElm.Kernel.Quotation exposing (Stuck)
import FormElm.Kernel.Readback exposing (Expose, QuoteMode(..))
import FormElm.Kernel.Reader exposing (Job(..))
import FormElm.Kernel.Term exposing (Quantity, RecApp, Term(..))
import FormElm.Kernel.ValueQuotation exposing (Open)
import FormElm.Kernel.Variable as Variable
import FormElm.Kernel.Work exposing (Instruction(..), Resume)


type alias Input =
    ( Ctx, Job )


type alias Plan =
    Instruction Input Term


done : Term -> Int -> Plan
done term left =
    Return (Ok ( term, left ))


read : Ctx -> Value -> Int -> Resume Input Term -> Plan
read ctx v fuel =
    Child fuel ( ctx, ReadValue v )


stuck : QuoteMode -> Ctx -> Neutral -> Int -> Resume Input Term -> Plan
stuck mode ctx n fuel resume =
    case mode of
        PreserveGlobals ->
            Child fuel ( ctx, ReadNeutral n ) (\term _ -> resume term fuel)

        UnfoldDefinitions ->
            Child fuel ( ctx, ReadNeutral n ) resume


collect : Ctx -> Int -> List Term -> (List Term -> Int -> Plan) -> List Value -> Plan
collect ctx fuel reversed resume values =
    case values of
        [] ->
            resume (List.reverse reversed) fuel

        v :: rest ->
            read ctx v fuel (\term left -> collect ctx left (term :: reversed) resume rest)


spine : Ctx -> Int -> String -> List Value -> Resume Input Term -> Plan
spine ctx fuel name args resume =
    collect ctx
        fuel
        []
        (\terms left -> resume (List.foldl (\arg fn -> App fn arg) (Global name) terms) left)
        args


binder : Open -> Ctx -> Int -> (Quantity -> String -> Term -> Term -> Term) -> Quantity -> String -> Value -> Closure -> Resume Input Term -> Plan
binder open ctx fuel build q name domain closure resume =
    read ctx
        domain
        fuel
        (\annotation available ->
            case open available closure (VNeutral (NVar ctx.depth)) of
                Err reason ->
                    Return (Err reason)

                Ok ( body, left ) ->
                    read (extendCtx name q domain Nothing ctx)
                        body
                        left
                        (\term remaining -> resume (build q name annotation term) remaining)
        )


head : Open -> Ctx -> Int -> Value -> Resume Input Term -> Plan
head open ctx fuel v resume =
    case v of
        VSort level ->
            resume (Sort level) fuel

        VPi q name domain codomain ->
            binder open ctx fuel Pi q name domain codomain resume

        VLam q name domain body ->
            binder open ctx fuel Lam q name domain body resume

        VInd name args ->
            spine ctx fuel name args resume

        VCtor name args ->
            spine ctx fuel name args resume

        VQuotType a r ->
            read ctx
                a
                fuel
                (\ta left -> read ctx r left (\tr -> resume (QuotType ta tr)))

        VQuotMk a r x ->
            read ctx
                a
                fuel
                (\ta first ->
                    read ctx
                        r
                        first
                        (\tr second -> read ctx x second (\tx -> resume (QuotMk ta tr tx)))
                )

        VNeutral neu ->
            Child fuel ( ctx, ReadNeutral neu ) resume


value : QuoteMode -> Expose -> Open -> Ctx -> Int -> Value -> Plan
value mode expose open ctx fuel v =
    if fuel <= 0 then
        Return (Err OutOfFuel)

    else
        case mode of
            PreserveGlobals ->
                head open ctx (fuel - 1) v (\term _ -> done term fuel)

            UnfoldDefinitions ->
                case expose fuel v of
                    Err reason ->
                        Return (Err reason)

                    Ok ( result, remaining ) ->
                        if remaining <= 0 then
                            Return (Err OutOfFuel)

                        else
                            head open ctx (remaining - 1) result done


recursor : QuoteMode -> Ctx -> Int -> Stuck -> Plan
recursor mode ctx fuel rec =
    collect ctx
        fuel
        []
        (\params first ->
            read ctx
                rec.motive
                first
                (\motive second ->
                    collect ctx
                        second
                        []
                        (\minors third ->
                            collect ctx
                                third
                                []
                                (\indices fourth ->
                                    stuck mode
                                        ctx
                                        rec.major
                                        fourth
                                        (\major -> done (Rec (RecApp rec.indName rec.motiveLevel params motive minors indices major)))
                                )
                                rec.indices
                        )
                        rec.minors
                )
        )
        rec.params


neutral : QuoteMode -> Ctx -> Int -> Neutral -> Plan
neutral mode ctx fuel neu =
    if fuel <= 0 then
        Return (Err OutOfFuel)

    else
        let
            left =
                fuel - 1
        in
        case neu of
            NVar level ->
                Return (Variable.quote fuel ctx.depth level |> Result.map (\term -> ( term, left )))

            NGlobal name ->
                done (Global name) left

            NApp fn arg ->
                stuck mode
                    ctx
                    fn
                    left
                    (\f first -> read ctx arg first (\a -> done (App f a)))

            NRec rec ->
                recursor mode ctx left rec

            NQuotLift ql ->
                read ctx
                    ql.a
                    left
                    (\a first ->
                        read ctx
                            ql.r
                            first
                            (\r second ->
                                read ctx
                                    ql.b
                                    second
                                    (\b third ->
                                        read ctx
                                            ql.f
                                            third
                                            (\f fourth ->
                                                read ctx
                                                    ql.h
                                                    fourth
                                                    (\h fifth ->
                                                        stuck mode ctx ql.q fifth (\q -> done (QuotLift a r b f h q))
                                                    )
                                            )
                                    )
                            )
                    )

            NQuotSound qs ->
                read ctx
                    qs.a
                    left
                    (\a first ->
                        read ctx
                            qs.r
                            first
                            (\r second ->
                                read ctx
                                    qs.x
                                    second
                                    (\x third ->
                                        read ctx
                                            qs.y
                                            third
                                            (\y fourth ->
                                                read ctx qs.rxy fourth (\p -> done (QuotSound a r x y p))
                                            )
                                    )
                            )
                    )


issue : QuoteMode -> (Ctx -> Expose) -> Open -> Int -> Input -> Plan
issue mode expose open fuel ( ctx, job ) =
    case job of
        ReadValue v ->
            value mode (expose ctx) open ctx fuel v

        ReadNeutral n ->
            neutral mode ctx fuel n
