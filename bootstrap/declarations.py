"""Module-level names: types, cases, effects and values, and reading written types."""
from dataclasses import dataclass, field

import syntax as s
import typesys as t
from errors import CompileError

UNSUPPORTED_TYPES = ("Reply", "Ack", "Decoded", "Pointer", "Reference")
UNSUPPORTED_CASES = ("Answered", "Unknown", "Ack", "Valid", "Invalid")


@dataclass
class TypeInfo:
    id: str
    decl: object
    scope: object
    params: list
    kinds: list = None  # True for each parameter that stands for effects
    alias: object = None  # resolved, once asked for
    cases: list = field(default_factory=list)
    busy: bool = False


@dataclass
class CaseInfo:
    name: str
    index: int
    union: object  # TypeInfo, or None for Option
    fields: list = None  # resolved types


@dataclass
class Operation:
    name: str
    index: int
    kind: str
    params: list
    result: object


@dataclass
class EffectInfo:
    id: str
    decl: object
    external: bool
    operations: dict = field(default_factory=dict)


@dataclass
class ValueInfo:
    id: str
    name: str
    decl: object
    scope: object
    type: object = None  # from the type line, or inferred for a constant without one
    type_params: list = field(default_factory=list)
    effect_params: list = field(default_factory=list)
    is_function: bool = False
    busy: bool = False


OPTION = TypeInfo("Option", None, None, ["T"], [False])
OPTION.cases = [CaseInfo("None", 0, OPTION, []), CaseInfo("Some", 1, OPTION, [t.TRigid("T")])]

SPACES = ("values", "types", "cases", "effects")


class Scope:
    """The names one module can see."""

    def __init__(self, module):
        self.module = module
        self.path = module.path
        self.values, self.types, self.cases, self.effects = {}, {}, {}, {}
        self.cases.update({case.name: case for case in OPTION.cases})
        self.exports = {}

    def fail(self, line, message):
        raise CompileError(self.path, line, message)

    # Reading types

    def lookup_type(self, line, name):
        if name in self.types:
            return self.types[name]
        if name == "Option":
            return OPTION
        if name in UNSUPPORTED_TYPES:
            self.fail(line, f"{name} is not supported yet")
        self.fail(line, f"{name} is not defined")

    def resolve(self, written, params):
        """`params` maps a type parameter's name to TRigid, or to Effects."""
        if isinstance(written, s.TypeRecord):
            names = [name for name, _ in written.fields]
            for name in names:
                if names.count(name) > 1:
                    self.fail(written.line, f"{name} is given twice")
            return t.TRecord({name: self.resolve(inner, params) for name, inner in written.fields})
        if isinstance(written, s.TypeFunction):
            passed, held = set(), set()
            for line, name in written.uses:
                if name in params and isinstance(params[name], t.Effects):
                    held |= params[name].held
                    passed |= params[name].passed
                elif name in self.effects:
                    passed.add(self.effects[name].id)
                else:
                    self.fail(line, f"{name} is not defined")
            return t.TFun(
                [self.resolve(p, params) for p in written.params],
                self.resolve(written.result, params),
                t.Effects(passed, held),
            )
        name, args, line = written.name, written.args, written.line
        if name in t.BASIC:
            return t.BASIC[name]
        if name in params:
            if args:
                self.fail(line, f"{name} takes no types")
            if isinstance(params[name], t.Effects):
                self.fail(line, f"{name} stands for effects, not a type")
            return params[name]
        if name in ("List", "Map"):
            wanted = 1 if name == "List" else 2
            if len(args) != wanted:
                self.fail(line, f"{name} takes {wanted} type{'s' if wanted > 1 else ''}")
            resolved = [self.resolve(a, params) for a in args]
            if name == "Map" and not (isinstance(resolved[0], t.TCon) and resolved[0].name in t.KEYS):
                self.fail(line, "map keys must be integer or string")
            return t.TCon(name, resolved)
        info = self.lookup_type(line, name)
        if len(args) != len(info.params):
            count = len(info.params)
            self.fail(line, f"{name} takes {count} type{'' if count == 1 else 's'}")
        kinds = kinds_of(info)
        resolved = [
            self.resolve_effects(a, params) if is_effects else self.resolve(a, params)
            for a, is_effects in zip(args, kinds)
        ]
        if info.decl is None or info.decl.cases is not None:
            return t.TCon(info.id, resolved)
        types = {p: r for p, r, effect in zip(info.params, resolved, kinds) if not effect}
        effects = {p: r for p, r, effect in zip(info.params, resolved, kinds) if effect}
        return t.substitute(alias_of(info), types, effects)

    def resolve_effects(self, written, params):
        if isinstance(written, s.TypeName) and not written.args:
            if isinstance(params.get(written.name), t.Effects):
                return params[written.name]
            if written.name in self.effects:
                return t.Effects(passed=[self.effects[written.name].id])
        self.fail(written.line, "an effect goes here")


def effect_names(scope, written, seen):
    """The names used in this written type where an effect is expected."""
    if isinstance(written, s.TypeRecord):
        for _, inner in written.fields:
            effect_names(scope, inner, seen)
    elif isinstance(written, s.TypeFunction):
        seen.update(name for _, name in written.uses)
        for inner in written.params + [written.result]:
            effect_names(scope, inner, seen)
    else:
        info = scope.types.get(written.name)
        kinds = kinds_of(info) if info else []
        for index, arg in enumerate(written.args):
            if index < len(kinds) and kinds[index] and isinstance(arg, s.TypeName):
                seen.add(arg.name)
            else:
                effect_names(scope, arg, seen)


def kinds_of(info):
    if info.kinds is None:
        # A type that refers to itself does not learn anything new from doing so.
        info.kinds = [False] * len(info.params)
        seen = set()
        decl = info.decl
        written = [decl.alias] if decl.cases is None else [f for _, _, fields in decl.cases for f in fields]
        for inner in written:
            effect_names(info.scope, inner, seen)
        info.kinds = [name in seen for name in info.params]
    return info.kinds


def parameters(names, kinds):
    return {
        name: t.Effects(held=[name]) if is_effects else t.TRigid(name)
        for name, is_effects in zip(names, kinds)
    }


def alias_of(info):
    if info.alias is None:
        if info.busy:
            info.scope.fail(info.decl.line, f"{info.decl.name} refers to itself")
        info.busy = True
        info.alias = info.scope.resolve(info.decl.alias, parameters(info.params, kinds_of(info)))
        info.busy = False
    return info.alias


def declare(module, scopes):
    """Build a module's scope. The modules it imports must be in `scopes` already."""
    scope = Scope(module)
    if module.name != "prelude":
        scope.values.update(scopes["prelude"].exports["values"])
    for imported in module.imports:
        source = scopes[imported.module]
        for line, name in imported.names:
            found = False
            for space in SPACES:
                if name in source.exports[space]:
                    getattr(scope, space)[name] = source.exports[space][name]
                    found = True
            # A union brings the cases its module exports.
            info = source.exports["types"].get(name)
            if info:
                for case in info.cases:
                    if case.name in source.exports["cases"]:
                        scope.cases[case.name] = case
            if not found or imported.module == "prelude":
                scope.fail(line, f"module {imported.module} does not export {name}")

    own = {space: {} for space in SPACES}

    def define(space, name, line, info):
        table = getattr(scope, space)
        builtin = space == "cases" and name in ("Some", "None")
        from_prelude = space == "values" and name in table and table[name].id.startswith("prelude.")
        if name in own[space] or (name in table and not from_prelude) or builtin:
            scope.fail(line, f"{name} is already defined")
        table[name] = own[space][name] = info

    declarations = module.declarations
    for decl in declarations:
        if isinstance(decl, s.TypeDecl):
            if decl.name in ("List", "Map", "Option") + UNSUPPORTED_TYPES:
                scope.fail(decl.line, f"{decl.name} is already defined")
            info = TypeInfo(f"{module.name}.{decl.name}", decl, scope, decl.params)
            define("types", decl.name, decl.line, info)
            for index, (line, name, _) in enumerate(decl.cases or []):
                if name in UNSUPPORTED_CASES and name == "Unknown":
                    scope.fail(line, f"{name} is reserved")
                case = CaseInfo(name, index, info)
                define("cases", name, line, case)
                info.cases.append(case)
    for decl in declarations:
        if isinstance(decl, s.EffectDecl):
            effect = EffectInfo(f"{module.name}.{decl.name}", decl, decl.external)
            if decl.external and module.name != "system":
                scope.fail(decl.line, f"the runtime does not supply {decl.name}")
            define("effects", decl.name, decl.line, effect)

    for info in own["types"].values():
        if info.decl.cases is None:
            alias_of(info)
        else:
            params = parameters(info.params, kinds_of(info))
            for case, (_, _, fields) in zip(info.cases, info.decl.cases):
                case.fields = [scope.resolve(f, params) for f in fields]

    for effect in own["effects"].values():
        for index, (line, kind, name, written) in enumerate(effect.decl.operations):
            if name in effect.operations:
                scope.fail(line, f"{name} is already defined")
            signature = scope.resolve(written, {})
            if signature.effects.all():
                scope.fail(line, "an operation does not say what it uses")
            if kind == "final" and not t.is_never(signature.result):
                scope.fail(line, "a final operation gives never")
            if kind != "final" and t.is_never(signature.result):
                scope.fail(line, f"a {kind} operation gives an answer")
            effect.operations[name] = Operation(name, index, kind, signature.params, signature.result)

    for decl in declarations:
        if not isinstance(decl, s.ValueDecl):
            continue
        info = ValueInfo(f"{module.name}.{decl.name}", decl.name, decl, scope)
        define("values", decl.name, decl.line, info)
        if decl.type is None:
            if isinstance(decl.value, s.Lambda):
                scope.fail(decl.value_line, f"{decl.name} needs a type line")
            continue
        seen = set()
        effect_names(scope, decl.type, seen)
        kinds = [name in seen for name in decl.params]
        info.type_params = [p for p, effect in zip(decl.params, kinds) if not effect]
        info.effect_params = [p for p, effect in zip(decl.params, kinds) if effect]
        info.type = scope.resolve(decl.type, parameters(decl.params, kinds))
        info.is_function = isinstance(info.type, t.TFun) and isinstance(decl.value, s.Lambda)

    for line, name in module.exports:
        found = False
        for space in SPACES:
            if name in own[space]:
                found = True
        if not found:
            scope.fail(line, f"{name} is not defined")
    scope.exports = {
        space: {name: info for name, info in own[space].items() if name in {n for _, n in module.exports}}
        for space in SPACES
    }
    scope.own = own
    return scope
