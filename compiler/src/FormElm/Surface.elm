module FormElm.Surface exposing
    ( Module
    , Decl(..)
    , SCtor
    , ProofBody(..)
    , STerm(..)
    , Tactic(..)
    , Branch
    , CaseArm
    , emptyModule
    )

{-| Surface AST for FormElm declarations (`theorem`, `refine`, `total`,
indexed GADT `type`, dependent definitions, and `by` tactic scripts).
-}

import FormElm.Kernel.Term as Term
import FormElm.Literal as Literal
import FormElm.Universe as Universe


type alias Module =
    { decls : List Decl
    }


emptyModule : Module
emptyModule =
    { decls = [] }


type Decl
    = TheoremDecl
        { name : String
        , ty : STerm
        , proof : ProofBody
        }
    | RefineDecl
        { name : String
        , ty : STerm
        , requires : Maybe STerm
        }
    | TotalDecl
        { name : String
        }
    | IndexedTypeDecl
        { name : String
        , params : List ( Term.Quantity, String, STerm )
        , indices : List ( Term.Quantity, String, STerm )
        , resultLevel : Term.Level
        , ctors : List SCtor
        }
    | DepDefDecl
        { name : String
        , ty : STerm
        , body : STerm
        }


type alias SCtor =
    { name : String
    , args : List ( Term.Quantity, String, STerm )
    , indexArgs : List STerm
    }


type ProofBody
    = TermProof STerm
    | TacticProof (List Tactic)


type STerm
    = SVar String
    | SInt Int
    | SLiteral Literal.Value
    | SNegate STerm
    | SInfix String STerm STerm
    | SSort Term.Level
    | SLevel (Universe.Expr String)
    | SPi Term.Quantity String STerm STerm
    | SLam Term.Quantity String STerm STerm
    | SFunction (List String) STerm
    | SApp STerm STerm
    | SLet String STerm STerm STerm
    | SBind String STerm STerm
    | SCase STerm (List Branch)
    | SList (List STerm)
    | SCons STerm STerm
    | SPair STerm STerm
    | STriple STerm STerm STerm
    | SEq STerm STerm
    | SNotEqual STerm STerm
    | SAnd STerm STerm
    | SOr STerm STerm
    | SRecord (List ( String, STerm ))
    | SFieldAccess STerm String
    | SRecordUpdate STerm (List ( String, STerm ))
    | SHole String


type alias Branch =
    { ctor : String, names : List String, body : STerm }


type alias CaseArm =
    { ctorName : String
    , binders : List String
    , tactics : List Tactic
    }


type Tactic
    = TIntro (List String)
    | TLet String (Maybe STerm) ProofBody
    | TRefl
    | TExact STerm
    | TApply STerm
    | TRewrite Bool STerm
    | TInduction String (List CaseArm)
    | TCases STerm (Maybe String) (List CaseArm)
    | TGeneralize STerm String
    | TDiscriminate String
    | TInjection String (List String)
    | TSimp (List STerm)
    | TCong STerm
    | TSplit (List CaseArm)
    | TLeft
    | TRight
    | TDestruct STerm (List String)
    | TContradiction
    | TOmega
    | TAuto
    | TDecide
    | THoleTactic String
    | TAt Int Tactic
