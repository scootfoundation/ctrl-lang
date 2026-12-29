# Grammar of the Trellis subset

This is milestone 0 of [the build plan](build-plan.md): the syntax the first compiler accepts. `tools/check_grammar.py` reads the rules out of this file and runs them against every example in [the reference](reference.md) and the cases in `tests/grammar/cases.txt`, so this page is what gets tested.

Notation: `"x"` is a literal token, `[ x ]` is optional, `{ x }` is zero or more, `|` separates alternatives.

## Tokens

- **Source** is UTF-8. Spaces, tabs and newlines separate tokens and otherwise mean nothing, with one exception, `indexOpen`.
- **Comments** run from `//` to the end of the line.
- **`lowerName`** is `[a-z][A-Za-z0-9]*` and names values, functions, fields, operations and modules. **`upperName`** is `[A-Z][A-Za-z0-9]*` and names types, type parameters, union cases and effects. The capital matters: in a pattern, `None` is a case and `none` is a new name.
- **`integerLiteral`** is `[0-9]+`. **`numberLiteral`** is `[0-9]+\.[0-9]+`. A minus sign is an operator, and there are no exponents.
- **`stringLiteral`** is text in double quotes on one line. The escapes are `\n`, `\r`, `\t`, `\"` and `\\`. Any other backslash is an error.
- **A template** is text between backticks, which may run over lines and holds values as `${ Expression }`. **`templateText`** is the text from the opening backtick, or from the `}` that ends a value, up to the next `${` or the closing backtick. It may be empty. Its escapes are those of a string, and `` \` `` and `\$`.
- **An html block** is what follows a backtick that touches the name `html`, up to the closing backtick. Its tokens are not those above. Between tags, **`markupText`** runs to the next `<`, `{`, `${` or backtick, where `` \` ``, `\<`, `\{` and `\$` stand for the character. Inside a tag there are only **`tagName`** and **`attributeName`**, both `[a-z][A-Za-z0-9]*` with no words reserved, `=`, `stringLiteral`, `{`, `>` and `/>`. In markup text, the spaces around a line break go with the break, and the lines left are joined by one space. A value in `{ }` or `${ }` is read as Trellis again.
- **`indexOpen`** is a `[` with nothing between it and the token before it, when that token is a `lowerName`, `)` or `]`. Every other `[` is the ordinary `"["`. So `list[0]` reads an element, and a `[` after a space or on a new line starts a list or a list pattern. Without this, `then rest` followed by an arm starting `[head, ...tail]` would read as an index.
- **Symbols**, longest first: `...` `=>` `|>` `==` `!=` `<=` `>=` `&&` `||` and then the single characters `( ) { } [ ] < > , ; : . = | + - * / % ! _`. `>>` is always two tokens.

These words are reserved and cannot be names:

`module` `exports` `import` `from` `type` `external` `effect` `query` `mutation` `pause` `once` `where` `is` `final` `uses` `try` `handle` `resume` `mutable` `on` `do` `if` `else` `match` `then` `return` `true` `false` `trusted`

These are reserved too, but belong to parts of the language outside the subset. The compiler reports "not supported yet" and the word:

`using`

`spawn` means something only before a name. `pure`, `state` and `shell` mean something only before `module`, and `number`, `single`, `integer`, `boolean`, `string`, `void` and `never` only in a type. Elsewhere they are ordinary names.

## Modules

```ebnf
Module       = [ "trusted" ] Role "module" ModuleName "exports" NameList ";" { Import } { Declaration } ;
Role         = "pure" | "state" | "shell" ;
ModuleName   = lowerName { "/" lowerName } ;
Import       = "import" NameList "from" Role "module" ModuleName ";" ;
NameList     = AnyName { "," AnyName } ;
AnyName      = lowerName | upperName ;

Declaration  = TypeDecl | EffectDecl | Function | Constant ;
TypeDecl     = "type" upperName [ TypeParams ] ( "=" Case { "|" Case } | ":" Type [ "where" lowerName ] ) ";" ;
Case         = upperName [ "(" Type { "," Type } ")" ] ;
TypeParams   = "<" upperName { "," upperName } ">" ;

EffectDecl   = [ "external" ] "effect" upperName [ TypeParams ] "{" Operation { Operation } "}" ;
Operation    = ( "query" | "mutation" | "pause" | "final" ) lowerName [ TypeParams ] ":" FunctionType ";" ;

Function     = lowerName [ TypeParams ] ":" Type lowerName "=" Expression ";" ;
Constant     = lowerName "=" Expression ";" ;
```

`Function` is a type line and the definition under it. Both must use the same name. Despite the rule's name it also covers a constant with a type line, such as `start: Order` then `start = Draft;`. A `Constant` without a type line cannot be a function. The checker enforces both.

## Types

```ebnf
Type         = [ "once" ] ( FunctionType | PlainType ) ;
FunctionType = Parameters "=>" PlainType [ "uses" EffectSet ] ;
Parameters   = "(" [ ParamType { "," ParamType } ] ")" | NamedType ;
ParamType    = [ "..." ] Type ;
PlainType    = NamedType | RecordType | "(" [ "once" ] FunctionType ")" ;
NamedType    = "number" | "single" | "integer" | "boolean" | "string" | "void" | "never"
             | upperName [ "<" TypeArg { "," TypeArg } ">" ] ;
TypeArg      = Type | [ "-" ] integerLiteral ;
RecordType   = "{" FieldType { "," FieldType } "}" ;
FieldType    = lowerName ":" Type ;
EffectSet    = Effect | "{" Effect { "," Effect } "}" ;
Effect       = upperName [ "<" TypeArg { "," TypeArg } ">" ] ;
```

A function that returns a function needs brackets round the result, as in `(number) => (number => number)`. That leaves only one function for a `uses` to belong to.

## Statements

```ebnf
FunctionBody = "{" { Statement } [ Try ] "}" ;
Block        = "{" { Statement } "}" ;
Statement    = Binding | Return | If | Expression ";" ;
Binding      = [ "mutable" ] lowerName "=" Expression ";" ;
Return       = "return" [ Expression ] ";" ;
If           = "if" "(" Expression ")" Block [ "else" ( Block | If ) ] ;

Try          = "try" Block "handle" "{" Clause { Clause } "}" ;
Clause       = "on" upperName "." lowerName "do" Lambda ";" ;
```

A `Try` can only be the last thing in a function's body. Its result, from the block or from a clause, is then the function's result, and nobody has to say what runs after it. To carry on afterwards, put the `try` in a function of its own.

## Expressions

```ebnf
Expression   = Lambda | Match | Choice | Pipe ;
Lambda       = LambdaParams "=>" ( FunctionBody | Expression ) ;
LambdaParams = lowerName | "(" [ ParamName { "," ParamName } ] ")" ;
ParamName    = [ "..." ] lowerName ;
Match        = "match" Pipe "{" Arm { Arm } "}" ;
Arm          = ArmPattern "then" ( Block | Expression ) ;
Choice       = "if" "(" Expression ")" "then" Expression "else" Expression ;

Pipe         = Or { "|>" PipeTarget } ;
PipeTarget   = ( upperName | [ upperName "." ] lowerName { "." lowerName } ) [ Arguments ] ;
Or           = And { "||" And } ;
And          = Compare { "&&" Compare } ;
Compare      = Sum [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) Sum ] { "is" Type } ;
Sum          = Product { ( "+" | "-" ) Product } ;
Product      = Unary { ( "*" | "/" | "%" ) Unary } ;
Unary        = ( "!" | "-" ) Unary | Spawn | Construct | Postfix ;
Spawn        = "spawn" Unary ;

Construct    = upperName [ Arguments ] ;
Postfix      = Primary { "." lowerName | Arguments | indexOpen Expression "]" } ;
Primary      = integerLiteral | numberLiteral | stringLiteral | "true" | "false"
             | lowerName | "resume" | Decode | Perform | Record | List | Template | Markup | "(" Expression ")" ;
Template     = "`" templateText { "${" Expression "}" templateText } "`" ;
Markup       = "html" "`" Element "`" ;
Element      = "<" tagName { Attribute } ( "/>" | ">" { Child } "</" tagName ">" ) ;
Attribute    = attributeName [ "=" ( stringLiteral | "{" Expression "}" ) ] ;
Child        = Element | markupText | "{" [ "..." ] Expression "}" | "${" Expression "}" ;
Perform      = upperName "." lowerName Arguments ;
Decode       = "decode" "<" Type ">" "(" Expression ")" ;
Arguments    = "(" [ Argument { "," Argument } ] ")" ;
Argument     = [ "..." ] Expression ;

Record       = "{" [ "..." Expression "," ] Field { "," Field } "}" ;
Field        = lowerName ":" Expression ;
List         = "[" [ Item { "," Item } ] "]" ;
Item         = [ "..." ] Expression ;
```

From loosest to tightest:

| Operators | Grouping |
| --- | --- |
| `|>` | left |
| `||` | left |
| `&&` | left |
| `==` `!=` `<` `<=` `>` `>=` | none: `a < b < c` is an error |
| `+` `-` | left |
| `*` `/` `%` | left |
| `!` and `-` in front | right |
| call, `.field`, `[index]` | left |

A lambda, a `match` or an `if` used as an operand needs brackets. A statement that starts with `if` is the `If` above, and the sides of a `Choice` are expressions, never blocks.

## Patterns

```ebnf
ArmPattern   = CasePattern | ListPattern | "_" ;
Pattern      = ArmPattern | lowerName ;
CasePattern  = upperName [ "(" Pattern { "," Pattern } ")" ] ;
ListPattern  = "[" "]" | "[" Pattern "," "..." ( lowerName | "_" ) "]" ;
```

An arm that is `_` catches whatever the arms above it leave. It has to leave something, and nothing can follow it. A whole arm cannot be a bare name.

## Where `;` goes

A `;` ends the module line, imports, `type` lines, operations, definitions, handler clauses and every statement except `if` and `try`. There is none after a type line above a definition, an `effect` block, an `if`, a `try` or a `match` arm. A definition or statement that happens to end in `}` still takes its `;`.

There are no trailing commas.

## Choosing without backtracking

A parser reading left to right needs more than the next token in three places:

- **`{` after `=>` or `then`** opens a record if the next tokens are `...` or a name and `:`. Otherwise it opens a block, so `{}` is an empty block. Anywhere else in an expression `{` is a record.
- **`(` in an expression** starts a lambda if its matching `)` is followed by `=>`.
- **`(` in a type** starts parameters if its matching `)` is followed by `=>`. Otherwise it brackets a function type.

## Html blocks

A block is another way of writing calls. `<p class="note">Hi ${name}</p>` is `p([class("note")], [text(`Hi ${name}`)])`, and `<br />` is `br([])`. An attribute with no value is given `true`, and `type` calls `typeAttribute`. The functions are those of the module that `html` is imported from, which the program does not have to import one by one, and the whole block is passed to `html`. The closing tag has to name the element it closes, which these rules do not say.

## Outside the subset

These fail to parse: `using`, `onRelease`, string templates, `check`, `model module`, and definitions with no body.

These parse, and the checker has to reject them: `Reply`, `Ack` and `Reference`; a `query` or `mutation` clause with a path that neither calls nor stores `resume`; and an imported or exported name that does not exist.

## Choices made here

The plan and reference left these open. Each takes the stricter option where there was one, since a rule is easier to relax than to tighten.

1. Capital letters separate cases, types and effects from values.
2. `[` is an index only when it touches what it indexes.
3. `try` comes last in a function's body.
4. Comparisons do not chain.
5. `else if` works, and `return;` leaves a `void` function early.
6. The string escapes listed under Tokens.
7. A list can hold any number of `...` parts, so `[...a, ...b]` joins two lists.
8. The right side of `|>` is a name, a case or an operation, with or without arguments. It cannot be a lambda.
9. A handler clause is written as a lambda, not as the name of a function.
10. A list pattern is `[]` or `[head, ...tail]`, with exactly one value before the `...`.
11. Names contain no underscores, and lists take no trailing comma.
