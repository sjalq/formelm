module FormElm.Kernel.TheoremStore exposing
    ( Collection
    , Event(..)
    , Names
    , check
    , decode
    , mark
    , marked
    , namespace
    , operations
    , protected
    , scheme
    )

{-| The concrete theorem, bound and quotient tables used by registration.
Only the bucket route is a parameter. In particular the comparison of full
names, retention of old bindings and decoding of a theorem event do not
depend on the distribution of names among buckets.
-}

import FormElm.Kernel.Checking as Checking
import FormElm.Kernel.Error exposing (KernelError)
import FormElm.Kernel.NameTable as Table exposing (Table)
import FormElm.Kernel.Registration exposing (State)
import FormElm.Kernel.SchemeWrite as Scheme
import FormElm.Kernel.Term exposing (Term)
import FormElm.Kernel.TheoremCheck as Driver
import FormElm.Levels as Levels


type Event ind opaque def
    = Inductive ind
    | Mutual (List String) ind
    | Opaque opaque
    | Definition def
    | RecursiveDefinition (List ( String, List Int )) def
    | Theorem String Term Term
    | JointTheorem (List ( String, List Int )) String Term Term


decode : Event ind opaque def -> Maybe ( String, Term, Term )
decode event =
    case event of
        Theorem name statement proof ->
            Just ( name, statement, proof )

        JointTheorem _ name statement proof ->
            Just ( name, statement, proof )

        _ ->
            Nothing


type alias Names i o c d =
    { inductive : String -> i -> Bool
    , opaque : String -> o -> Bool
    , constructor : String -> c -> Bool
    , definition : String -> d -> Bool
    }


protected : String -> Bool
protected name =
    Levels.reserved name || String.startsWith "$p:" name


namespace : (String -> List Bool) -> Names i o c d -> Driver.Namespace i o c d (Table Term)
namespace route names =
    { inductive = names.inductive
    , opaque = names.opaque
    , constructor = names.constructor
    , definition = names.definition
    , raw = Table.get route
    , protected = protected
    }


type alias Collection uses =
    { empty : uses
    , collect : Table (List Int) -> Term -> uses -> uses
    , size : uses -> Int
    , dense : uses -> Int -> Bool
    , excessive : List Int -> Bool
    , values : uses -> List Int
    }


scheme : (String -> List Bool) -> Collection uses -> Scheme.Services (Table (List Int)) uses
scheme route collection =
    { empty = collection.empty
    , collect = collection.collect
    , size = collection.size
    , dense = collection.dense
    , excessive = collection.excessive
    , values = collection.values
    , insert = Table.insert route
    }


mark : (String -> List Bool) -> String -> Table Bool -> Table Bool
mark route name flags =
    Table.insert route name True flags


marked : (String -> List Bool) -> String -> Table Bool -> Bool
marked route name flags =
    Maybe.withDefault False (Table.get route name flags)


operations :
    (String -> List Bool)
    -> Collection uses
    -> Driver.Store (Table (List Int)) (Table Term) (Table Bool) (Event ind opaque def) uses
operations route collection =
    { scheme = scheme route collection
    , insert = Table.insert route
    , mark = mark route
    , theorem = Theorem
    }


check :
    (String -> List Bool)
    -> Names i o c d
    -> Collection uses
    -> (Table Bool -> Term -> Bool)
    -> (State i o c d g (Table (List Int)) (Table Term) (Table Bool) (Event ind opaque def) -> Checking.Services usage)
    -> State i o c d g (Table (List Int)) (Table Term) (Table Bool) (Event ind opaque def)
    -> String
    -> Term
    -> Term
    -> Result KernelError (State i o c d g (Table (List Int)) (Table Term) (Table Bool) (Event ind opaque def))
check route names collection depends resolve =
    Driver.check (namespace route names) (Driver.assemble (operations route collection) depends) resolve
