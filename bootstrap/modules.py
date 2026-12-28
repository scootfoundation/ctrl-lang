"""Finding, parsing and ordering the modules of a program.

Module `a/b` is the file `a/b.ctrl` under the source root. The modules in
`library/` come with the compiler.
"""
from pathlib import Path

from errors import CompileError
from parser import parse

LIBRARY = Path(__file__).resolve().parent.parent / "library"
BUILT_IN_MODULES = ("prelude", "system")


def load(root):
    """Return the parsed modules, each after the modules it imports."""
    root = Path(root)
    loaded, order, loading = {}, [], []

    def visit(name, path, line):
        if name in loading:
            raise CompileError(path, line, "import cycle: " + " -> ".join(loading + [name]))
        if name in loaded:
            return
        base = LIBRARY if name in BUILT_IN_MODULES else root
        source = base / f"{name}.ctrl"
        if not source.is_file():
            raise CompileError(path, line, f"no module {name}")
        try:
            text = source.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            raise CompileError(source, 1, "the file is not UTF-8")
        module = parse(source, text)
        if module.name != name:
            raise CompileError(source, module.line, f"this module should be named {name}")
        module.path = source
        loading.append(name)
        for imported in module.imports:
            visit(imported.module, source, imported.line)
        loading.pop()
        loaded[name] = module
        order.append(module)

    visit("prelude", LIBRARY / "prelude.ctrl", 1)
    visit("main", root / "main.ctrl", 1)
    return order
