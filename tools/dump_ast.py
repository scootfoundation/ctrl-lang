#!/usr/bin/env python3
"""The syntax tree the Python stage builds, in the form compiler/dump.ctrl writes."""
import sys
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT_DIR / "bootstrap"))

import syntax as s  # noqa: E402
from errors import CompileError  # noqa: E402
from parser import parse  # noqa: E402


def lst(items):
    return "[" + " ".join(items) + "]"


def node(tag, line, *parts):
    return "(" + " ".join([tag, str(line), *parts]) + ")"


def flag(value):
    return "yes" if value else "no"


def quote(text):
    for old, new in (("\\", "\\\\"), ('"', '\\"'), ("\n", "\\n"), ("\r", "\\r"), ("\t", "\\t")):
        text = text.replace(old, new)
    return f'"{text}"'


def names(pairs):
    return lst(node("name", line, text) for line, text in pairs)


def exprs(items):
    return lst(map(dump, items))


def optional(value):
    return "-" if value is None else dump(value)


def dump(n):
    at = n.line
    match type(n).__name__:
        case "Module":
            return node("module", at, n.role, n.name, names(n.exports), exprs(n.imports), exprs(n.declarations))
        case "Import":
            return node("import", at, names(n.names), n.module)
        case "TypeDecl":
            if n.cases is None:
                body = dump(n.alias)
            else:
                body = lst(node("case", line, name, exprs(fields)) for line, name, fields in n.cases)
            return node("type", at, n.name, lst(n.params), body)
        case "EffectDecl":
            operations = lst(node("operation", line, kind, name, dump(t)) for line, kind, name, t in n.operations)
            return node("effect", at, n.name, operations, flag(n.external))
        case "ValueDecl":
            return node("value", at, n.name, lst(n.params), optional(n.type), dump(n.value), str(n.value_line))
        case "TypeName":
            return node("typename", at, n.name, exprs(n.args))
        case "TypeFunction":
            return node("function", at, exprs(n.params), dump(n.result), names(n.uses))
        case "TypeRecord":
            return node("recordtype", at, lst(f"{name}:{dump(t)}" for name, t in n.fields))
        case "Int":
            return node("int", at, str(n.value))
        case "Num":
            return node("num", at, n.text)
        case "Str":
            return node("str", at, quote(n.value))
        case "Bool":
            return node("bool", at, flag(n.value))
        case "Var":
            return node("var", at, n.name)
        case "Resume":
            return node("resume", at)
        case "Construct":
            return node("construct", at, n.name, "-" if n.args is None else exprs(n.args))
        case "Perform":
            return node("perform", at, n.effect, n.op, exprs(n.args))
        case "Call":
            return node("call", at, dump(n.function), exprs(n.args))
        case "Field":
            return node("field", at, dump(n.record), n.name)
        case "Index":
            return node("index", at, dump(n.list), dump(n.index))
        case "Record":
            items = lst(f"{name}:{dump(value)}" for _, name, value in n.items)
            return node("record", at, optional(n.spread), items)
        case "ListLit":
            return node("list", at, lst(f"{flag(spread)}:{dump(value)}" for spread, value in n.items))
        case "Lambda":
            return node("lambda", at, lst(n.params), dump(n.body))
        case "Match":
            return node("match", at, dump(n.subject), exprs(n.arms))
        case "Arm":
            return node("arm", at, dump(n.pattern), dump(n.body))
        case "Binary":
            return node("binary", at, n.op, dump(n.left), dump(n.right))
        case "Unary":
            return node("unary", at, n.op, dump(n.operand))
        case "Block":
            return node("block", at, exprs(n.statements))
        case "Let":
            return node("let", at, n.name, dump(n.value), flag(n.mutable))
        case "Return":
            return node("return", at, optional(n.value))
        case "If":
            return node("if", at, dump(n.condition), dump(n.then), optional(n.otherwise))
        case "ExprStmt":
            return node("expression", at, dump(n.value))
        case "Try":
            return node("try", at, dump(n.block), exprs(n.clauses), str(n.handle_line))
        case "Clause":
            return node("clause", at, n.effect, n.op, dump(n.function))
        case "PWild":
            return node("any", at)
        case "PName":
            return node("bind", at, n.name)
        case "PCase":
            return node("casepattern", at, n.name, exprs(n.args))
        case "PNil":
            return node("nil", at)
        case "PCons":
            return node("cons", at, dump(n.head), dump(n.tail))
    raise TypeError(type(n).__name__)


def show(path):
    """What `ctrlc parse <path>` prints for one file."""
    try:
        return dump(parse(path, Path(path).read_text()))
    except CompileError as error:
        return f"error {error.line}: {error.message}"


if __name__ == "__main__":
    for path in sys.argv[1:]:
        print("=== " + path)
        print(show(path))
