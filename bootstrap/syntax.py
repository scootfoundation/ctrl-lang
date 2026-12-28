"""The syntax tree. Every node knows its line. The checker adds `type` and friends."""


class Node:
    fields = ()

    def __init__(self, line, *values):
        assert len(values) == len(self.fields), type(self).__name__
        self.line = line
        for name, value in zip(self.fields, values):
            setattr(self, name, value)


def node(name, *fields):
    return type(name, (Node,), {"fields": fields})


# Types as written
TypeName = node("TypeName", "name", "args")
TypeFunction = node("TypeFunction", "params", "result", "uses")
TypeRecord = node("TypeRecord", "fields")

# Expressions
Int = node("Int", "value")
Num = node("Num", "value")
Str = node("Str", "value")
Bool = node("Bool", "value")
Var = node("Var", "name")
Resume = node("Resume")
Construct = node("Construct", "name", "args")  # args is None without brackets
Perform = node("Perform", "effect", "op", "args")
Call = node("Call", "function", "args")
Field = node("Field", "record", "name")
Index = node("Index", "list", "index")
Record = node("Record", "spread", "items")  # items: [(name, expression)]
ListLit = node("ListLit", "items")  # [(spread, expression)]
Lambda = node("Lambda", "params", "body")  # body: expression or Block
Match = node("Match", "subject", "arms")  # [Arm]
Arm = node("Arm", "pattern", "body")
Binary = node("Binary", "op", "left", "right")
Unary = node("Unary", "op", "operand")

# Statements
Block = node("Block", "statements")
Let = node("Let", "name", "value", "mutable")
Return = node("Return", "value")
If = node("If", "condition", "then", "otherwise")
ExprStmt = node("ExprStmt", "value")
Try = node("Try", "block", "clauses", "handle_line")
Clause = node("Clause", "effect", "op", "function")

# Patterns
PWild = node("PWild")
PName = node("PName", "name")
PCase = node("PCase", "name", "args")
PNil = node("PNil")
PCons = node("PCons", "head", "tail")

# Declarations
TypeDecl = node("TypeDecl", "name", "params", "cases", "alias")  # cases: [(line, name, [type])]
EffectDecl = node("EffectDecl", "name", "operations", "external")  # [(line, kind, name, type)]
ValueDecl = node("ValueDecl", "name", "params", "type", "value", "value_line")
Import = node("Import", "names", "module")  # names: [(line, name)]
Module = node("Module", "role", "name", "exports", "imports", "declarations")
