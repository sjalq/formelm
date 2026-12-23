module MultiverseCore exposing
    ( GenerationOutcome(..)
    , HoleKind(..)
    , Level(..)
    , ModelAccessInput
    , Permission(..)
    , Scope
    , TxAction(..)
    , TxState(..)
    , canDesign
    , canMerge
    , canWrite
    , decideOutcome
    , delegatedPermission
    , isReady
    , resolveModelAccess
    , stepTx
    )

{-| Pure Elm domain core copied from `../multiverse`:

  - `Server.Rights.delegatedPermission` (consent ceiling & live grant)
  - `ModelAccess` (`Level`, `canWrite`, `canDesign`, `canMerge`)
  - `Access.Policy.modelAccess` (fail-closed authorization matrix)
  - `Store.Transaction` (staged-before-publish MITI commit lifecycle)
  - `Schema.Evolve` (B19 blocking-holes release gate)

This file is 100% standard Elm: `elm-format`, `elm-review`, and Elm LSPs work
on it with zero changes. All formal proofs live in `VerifiedMultiverse.felm`.

-}

-- ====== 1. RIGHTS & DELEGATION CEILING (from Server/Rights.elm) ======


type Permission
    = ViewPermission
    | EditPermission


type alias Scope =
    { grant : Permission
    , ceiling : Permission
    }


{-| Verbatim from `multiverse/src/Server/Rights.elm`:
A delegated credential cannot exceed either its consent ceiling or the live grant.
-}
delegatedPermission : Scope -> Permission
delegatedPermission scope =
    case ( scope.grant, scope.ceiling ) of
        ( EditPermission, EditPermission ) ->
            EditPermission

        _ ->
            ViewPermission



-- ====== 2. MODEL ACCESS & POLICY MATRIX (from shared/ModelAccess.elm & Access/Policy.elm) ======


type Level
    = View
    | Records
    | MergeRecords
    | Design
    | Migrate


canWrite : Level -> Bool
canWrite access =
    case access of
        View ->
            False

        _ ->
            True


canDesign : Level -> Bool
canDesign access =
    case access of
        View ->
            False

        Records ->
            False

        MergeRecords ->
            False

        Design ->
            True

        Migrate ->
            True


canMerge : Level -> Bool
canMerge access =
    case access of
        MergeRecords ->
            True

        Migrate ->
            True

        _ ->
            False


type alias ModelAccessInput =
    { permission : Permission
    , isCredential : Bool
    , fullBulk : Bool
    , designer : Bool
    }


{-| Exact decision matrix from `multiverse/src/Access/Policy.elm:modelAccess`:

  - `ViewPermission` always fails closed to `View`.
  - API credentials (`isCredential == True`) are capped at `Records`.
  - Non-designers never obtain `Design` or `Migrate`.
  - Actors without full bulk access (`fullBulk == False`) never obtain `MergeRecords` or `Migrate`.

-}
resolveModelAccess : ModelAccessInput -> Level
resolveModelAccess input =
    case input.permission of
        ViewPermission ->
            View

        EditPermission ->
            if input.isCredential then
                Records

            else if not input.designer then
                if input.fullBulk then
                    MergeRecords

                else
                    Records

            else if input.fullBulk then
                Migrate

            else
                Design



-- ====== 3. TRANSACTION STAGING & PUBLISH MITI (from Store/Transaction.elm) ======


type TxState
    = Open
    | Staged
    | Committed
    | Discarded


type TxAction
    = DoStage
    | DoPublish
    | DoDiscard


{-| Staging cannot change a ref; publishing requires a staged proof-of-work;
committed and discarded transactions are permanently terminal.
-}
stepTx : TxState -> TxAction -> Maybe TxState
stepTx state action =
    case ( state, action ) of
        ( Open, DoStage ) ->
            Just Staged

        ( Open, DoDiscard ) ->
            Just Discarded

        ( Staged, DoPublish ) ->
            Just Committed

        ( Staged, DoDiscard ) ->
            Just Discarded

        _ ->
            Nothing



-- ====== 4. SCHEMA EVOLUTION BLOCKING HOLES GATE (from Schema/Evolve.elm B19) ======


type HoleKind
    = AmbiguousIdentitySwap
    | MissingDefault
    | NarrowedType


type GenerationOutcome
    = Blocked (List HoleKind)
    | Ready


decideOutcome : List HoleKind -> GenerationOutcome
decideOutcome holes =
    case holes of
        [] ->
            Ready

        h :: rest ->
            Blocked (h :: rest)


isReady : GenerationOutcome -> Bool
isReady outcome =
    case outcome of
        Ready ->
            True

        Blocked _ ->
            False
