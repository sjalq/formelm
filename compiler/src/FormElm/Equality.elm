module FormElm.Equality exposing (function, isMember, member, memberName, operands, test)

{-| Derive Boolean equality for a closed Elm data type. Each constructor
of the left value gets a function of the right value. Recursion is only
through the induction hypotheses of the left value. Any function field,
opaque type, unknown parameter or unchecked dependency rejects the whole
comparison, even if it appears in only one constructor.
-}

import FormElm.Characters as Characters
import FormElm.Eliminate as Eliminate
import FormElm.Interfaces as Interfaces
import FormElm.Kernel as K
import FormElm.Kernel.Term exposing (Level(..), Quantity(..), Term(..))
import FormElm.Machine as Machine


memberName : String
memberName =
    "elm/core:List:value:member"


member : K.VerifiedEnv -> Term -> Result String Term
member env ty =
    function env ty
        |> Result.map
            (\same ->
                Lam QMany "item" ty (App (App (Global (Interfaces.sequenceName "any")) ty) (App same (Var 0)))
            )


function : K.VerifiedEnv -> Term -> Result String Term
function env ty =
    test env ty (Var 1) (Var 0)
        |> Result.map (Lam QMany "x" ty << Lam QMany "y" ty)


test : K.VerifiedEnv -> Term -> Term -> Term -> Result String Term
test env ty left right =
    if closed ty then
        derive env [] ty left right

    else
        Err "Equality requires a concrete data type with no function fields."


closed : Term -> Bool
closed ty =
    case ty of
        App f x ->
            closed f && closed x

        Global _ ->
            True

        _ ->
            False


bool : Term
bool =
    Global "Bool"


derive : K.VerifiedEnv -> List Term -> Term -> Term -> Term -> Result String Term
derive env path ty left right =
    let
        binary key =
            Ok (App (App (Global key) left) right)
    in
    if ty == Global Characters.string then
        binary (Characters.value "equal")

    else if ty == Global Characters.character then
        binary (Characters.value "equalLetters")

    else if ty == Global Machine.tipe then
        binary (Machine.value "equal")

    else if ty == Global "Nat" then
        binary "eqNatBool"

    else if ty == Global "Unit" then
        Ok (Global "True")

    else if ty == bool then
        Ok
            (Rec
                { indName = "Bool"
                , motiveLevel = LType 0
                , params = []
                , motive = Lam QMany "_" bool bool
                , minors = [ App (Global "notBool") right, right ]
                , indices = []
                , major = left
                }
            )

    else if List.any (repeats ty) path then
        Err "Equality for nested recursive occurrences needs a structural hypothesis."

    else
        case K.unrollApp ty of
            ( Global name, params ) ->
                case K.lookupInd name env of
                    Just family ->
                        if family.resultLevel == LType 0 && List.isEmpty family.indices && List.length family.params == List.length params then
                            compareData env (ty :: path) family params ty left right

                        else
                            Err ("Equality needs a fully applied ordinary Elm data type at '" ++ name ++ "'.")

                    Nothing ->
                        Err ("Cannot compare the opaque or uncertified type '" ++ name ++ "'.")

            _ ->
                Err "Cannot compare a function or an unknown type."


{-| Nested containers such as List (List Bool) get smaller as types.
Reject a recursive visit with the same head unless it is a proper part
of the earlier type. Direct recursion always uses the kernel hypothesis.
-}
repeats : Term -> Term -> Bool
repeats ty earlier =
    let
        contains t =
            case t of
                App f x ->
                    ty == x || contains f || contains x

                _ ->
                    False
    in
    Tuple.first (K.unrollApp ty) == Tuple.first (K.unrollApp earlier) && not (contains earlier)


compareData : K.VerifiedEnv -> List Term -> K.IndDecl -> List Term -> Term -> Term -> Term -> Result String Term
compareData env path family params ty left right =
    let
        outer =
            Eliminate.plan env family params left (LType 0) (Pi QMany "other" ty bool)

        inner =
            Eliminate.plan env family params (Var 0) (LType 0) bool

        bind split ctor body =
            let
                branch =
                    Eliminate.branch split ctor
            in
            Eliminate.wrap Lam (branch.fields ++ branch.hypotheses) body

        compareWith first =
            let
                second ctor =
                    if first.name == ctor.name then
                        compareFields env path outer first |> Result.map (bind inner ctor)

                    else
                        Ok (bind inner ctor (Global "False"))
            in
            traverse second family.ctors
                |> Result.map (Eliminate.finish inner >> Lam QMany "other" ty >> bind outer first)
    in
    if List.isEmpty params && List.all (\c -> List.isEmpty c.args) family.ctors then
        let
            split major =
                Eliminate.plan env family [] major (LType 0) bool

            match c d =
                if c.name == d.name then
                    Global "True"

                else
                    Global "False"

            minor c =
                Eliminate.finish (split right) (List.map (match c) family.ctors)
        in
        Ok (Eliminate.finish (split left) (List.map minor family.ctors))

    else
        traverse compareWith family.ctors
            |> Result.map (\minors -> App (Eliminate.finish outer minors) right)


compareFields : K.VerifiedEnv -> List Term -> Eliminate.Plan -> K.CtorDecl -> Result String Term
compareFields env path outer ctor =
    let
        branch =
            Eliminate.branch outer ctor

        count =
            List.length branch.fields + List.length branch.hypotheses

        step i ih fields =
            case fields of
                [] ->
                    Ok (Global "True")

                ( ( q, _, field ), ( _, _, raw ) ) :: rest ->
                    let
                        -- Both branches bind fields, then hypotheses. The
                        -- right value itself separates the two telescopes.
                        y =
                            Var (count - i - 1)

                        x =
                            Var (count + 1 + count - i - 1)

                        combine same others =
                            if others == Global "True" then
                                same

                            else
                                App (App (Global "andBool") same) others
                    in
                    if q /= QMany || not (closed field) then
                        Err "Equality requires ordinary fields of closed data types."

                    else if K.isDirectRecArgWithParams outer.family raw /= Nothing then
                        Result.map (combine (App (Var (count + ih)) y)) (step (i + 1) (ih - 1) rest)

                    else
                        Result.map2 combine (derive env path field x y) (step (i + 1) ih rest)
    in
    step 0 (List.length branch.hypotheses) (List.map2 Tuple.pair branch.fields ctor.args)


traverse : (a -> Result String b) -> List a -> Result String (List b)
traverse f =
    List.foldr (\item -> Result.map2 (::) (f item)) (Ok [])


{-| Recover familiar Elm notation only for an exact expansion of the
checked comparison. A recursor with different branches must keep them.
-}
operands : K.VerifiedEnv -> Term -> Maybe ( Term, Term )
operands env term =
    let
        confirm r y =
            let
                ty =
                    List.foldl (\p f -> App f p) (Global r.indName) r.params
            in
            if test env ty r.major y == Ok term then
                Just ( r.major, y )

            else
                Nothing
    in
    case term of
        App (App (Global op) x) y ->
            if List.member op [ Machine.value "equal", Characters.value "equal", Characters.value "equalLetters", "eqNatBool" ] then
                Just ( x, y )

            else
                Nothing

        App (Rec r) y ->
            confirm r y

        Rec r ->
            case r.minors of
                [ App (Global "notBool") _, y ] ->
                    confirm r y

                (Rec branch) :: _ ->
                    confirm r branch.major

                _ ->
                    Nothing

        _ ->
            Nothing


isMember : K.VerifiedEnv -> Term -> Bool
isMember env term =
    case term of
        Lam QMany _ ty (App (App (Global op) _) _) ->
            op == Interfaces.sequenceName "any" && member env ty == Ok term

        _ ->
            False
