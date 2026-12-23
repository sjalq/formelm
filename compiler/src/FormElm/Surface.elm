module FormElm.Surface exposing
    ( Module
    , Decl(..)
    , SCtor
    , ProofBody(..)
    , STerm(..)
    , Tactic(..)
    , CaseArm
    , emptyModule
    )

{-| Surface AST for FormElm declarations (`theorem`, `refine`, `total`,
indexed GADT `type`, dependent definitions, and `by` tactic scripts).
-}

import FormElm.Kernel as K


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
        }
    | TotalDecl
        { name : String
        }
    | IndexedTypeDecl
        { name : String
        , params : List ( K.Quantity, String, STerm )
        , indices : List ( K.Quantity, String, STerm )
        , resultLevel : K.Level
        , ctors : List SCtor
        }
    | DepDefDecl
        { name : String
        , ty : STerm
        , body : STerm
        }


type alias SCtor =
    { name : String
    , args : List ( K.Quantity, String, STerm )
    , indexArgs : List STerm
    }


type ProofBody
    = TermProof STerm
    | TacticProof (List Tactic)


type STerm
    = SVar String
    | SSort K.Level
    | SPi K.Quantity String STerm STerm
    | SLam K.Quantity String STerm STerm
    | SApp STerm STerm
    | SLet String STerm STerm STerm
    | SList (List STerm)
    | SCons STerm STerm
    | SPair STerm STerm
    | SEq STerm STerm


type alias CaseArm =
    { ctorName : String
    , binders : List String
    , tactics : List Tactic
    }


type Tactic
    = TIntro (List String)
    | TRefl
    | TExact STerm
    | TApply STerm
    | TRewrite Bool STerm
    | TInduction String (List CaseArm)
    | TCases String (List CaseArm)
    | TGeneralize STerm String
    | TDiscriminate String
    | TInjection String (List String)
    | TSimp
    | TCong STerm
