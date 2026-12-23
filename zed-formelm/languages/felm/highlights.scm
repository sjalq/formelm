; FormElm (.felm) Tree-sitter highlights extending Elm

[
  (line_comment)
  (block_comment)
] @comment

; Elm & FormElm Keywords
;-----------------------
[
  (module)
  (import)
  (exposing)
  (port)
  (type)
  (alias)
  (infix)
  (as)
  (case)
  (of)
  "if"
  "then"
  "else"
  "let"
  "in"
] @keyword

; FormElm declaration & proof keywords
((lower_case_identifier) @keyword
  (#match? @keyword "^(theorem|refine|total|def|by)$"))

; FormElm proof tactics
((lower_case_identifier) @function.builtin
  (#match? @function.builtin "^(intro|refl|simp|exact|apply|rewrite|induction|cases|split|left|right|destruct|contradiction|omega|decide|generalize|discriminate|injection|cong)$"))

; FormElm universes, logic & proof builtins
((upper_case_identifier) @type.builtin
  (#match? @type.builtin "^(Prop|Type|Empty|TrueProp|Eq|And|Or|Not|LeNat|LtNat|Quot|QuotMk|QuotLift|QuotSound|Nat|Vec|Fin|ScopedTerm|Cmd|Sub|Program|Html)$"))

((upper_case_identifier) @constant.builtin
  (#match? @constant.builtin "^(Refl|Triv|MkAnd|OrLeft|OrRight|LeRefl|LeSucc|Zero|Succ|VNil|VCons|Left|Right)$"))

; Punctuation
;------------
(double_dot) @punctuation.special

[
  ","
  "|"
  (dot)
] @punctuation.delimiter

[
  "("
  ")"
  "{"
  "}"
  "["
  "]"
] @punctuation.bracket

; Types & Constructors
;---------------------
(upper_case_identifier) @type
(upper_case_qid (upper_case_identifier) @type)

; Literals
;---------
(number_constant_expr) @number
(string_constant_expr) @string
(char_constant_expr) @string.special

; Operators
;----------
[
  (operator_identifier)
  (eq)
  (colon)
  (arrow)
  (backslash)
] @operator

; Variables & Functions
;----------------------
(value_declaration
  functionDeclarationLeft: (function_declaration_left
    (lower_case_identifier) @function))

(type_annotation
  name: (lower_case_identifier) @function)

(function_call_expr
  target: (value_expr
    (value_qid
      (lower_case_identifier) @function)))

(lower_case_identifier) @variable
