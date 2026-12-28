"""Types, effect sets and unification.

An effect set on a function type has two parts, and the difference is what the
function's value looks like at run time.

- `passed` effects are written by name in the type. The caller of the value
  passes in their handlers.
- `held` effects come from a type parameter. The value captured their handlers
  where it was made, so the caller passes nothing.

Calling the value needs both.
"""
import itertools

_ids = itertools.count()


class TVar:
    """A type not yet known. `allowed` limits it to some basic types."""

    def __init__(self, allowed=None):
        self.id = next(_ids)
        self.ref = None
        self.allowed = allowed


class TCon:
    """A built-in type or a union. Arguments are types, or Effects."""

    def __init__(self, name, args=()):
        self.name, self.args = name, list(args)


class TRigid:
    """A type parameter, seen from inside its own declaration."""

    def __init__(self, name):
        self.name = name


class TFun:
    def __init__(self, params, result, effects):
        self.params, self.result, self.effects = list(params), result, effects


class TRecord:
    def __init__(self, fields):
        self.fields = dict(sorted(fields.items()))


class EVar:
    """What an effect parameter turns out to stand for at one use."""

    def __init__(self):
        self.items = set()


class Effects:
    def __init__(self, passed=(), held=(), metas=()):
        self.passed = frozenset(passed)
        self.held = frozenset(held)
        self.metas = tuple(metas)

    def all(self):
        found = set(self.passed) | self.held
        for meta in self.metas:
            found |= meta.items
        return found


PURE = Effects()
INTEGER, NUMBER, BOOLEAN = TCon("integer"), TCon("number"), TCon("boolean")
STRING, VOID, NEVER = TCon("string"), TCon("void"), TCon("never")
BASIC = {t.name: t for t in (INTEGER, NUMBER, BOOLEAN, STRING, VOID, NEVER)}

NUMERIC = frozenset({"integer", "number"})
ADDABLE = frozenset({"integer", "number", "string"})
COMPARABLE = frozenset({"integer", "number", "boolean", "string"})
KEYS = frozenset({"integer", "string"})


def prune(t):
    while isinstance(t, TVar) and t.ref is not None:
        t = t.ref
    return t


def is_never(t):
    t = prune(t)
    return isinstance(t, TCon) and t.name == "never"


def occurs(var, t):
    t = prune(t)
    if t is var:
        return True
    if isinstance(t, TCon):
        return any(occurs(var, a) for a in t.args if not isinstance(a, Effects))
    if isinstance(t, TFun):
        return any(occurs(var, p) for p in t.params) or occurs(var, t.result)
    if isinstance(t, TRecord):
        return any(occurs(var, f) for f in t.fields.values())
    return False


def absorb(source, target):
    """Make the effects in `source` part of `target`. False if it cannot take them."""
    extra = source.all() - target.passed - target.held
    if not extra:
        return True
    if target.metas:
        target.metas[0].items |= extra
        return True
    return False


def unify(a, b):
    """Make two types the same. Returns False if they cannot be."""
    a, b = prune(a), prune(b)
    if a is b:
        return True
    if isinstance(b, TVar) and not isinstance(a, TVar):
        a, b = b, a
    if isinstance(a, TVar):
        if isinstance(b, TVar):
            if a.allowed is not None:
                both = a.allowed if b.allowed is None else a.allowed & b.allowed
                if not both:
                    return False
                b.allowed = both
        else:
            if a.allowed is not None and not (isinstance(b, TCon) and b.name in a.allowed):
                return False
            if occurs(a, b):
                return False
        a.ref = b
        return True
    if type(a) is not type(b):
        return False
    if isinstance(a, TCon):
        if a.name != b.name or len(a.args) != len(b.args):
            return False
        for x, y in zip(a.args, b.args):
            if isinstance(x, Effects):
                if not (absorb(x, y) and absorb(y, x)):
                    return False
            elif not unify(x, y):
                return False
        return True
    if isinstance(a, TRigid):
        return a.name == b.name
    if isinstance(a, TRecord):
        return list(a.fields) == list(b.fields) and all(unify(a.fields[k], b.fields[k]) for k in a.fields)
    return (
        len(a.params) == len(b.params)
        and a.effects.passed == b.effects.passed
        and all(unify(x, y) for x, y in zip(a.params, b.params))
        and unify(a.result, b.result)
        and absorb(a.effects, b.effects)
        and absorb(b.effects, a.effects)
    )


def substitute(t, types, effects):
    """Replace type parameters. `types` maps names to types, `effects` names to Effects."""
    t = prune(t)
    if isinstance(t, TRigid):
        return types.get(t.name, t)
    if isinstance(t, TCon):
        if not t.args:
            return t
        return TCon(t.name, [
            substitute_effects(a, effects) if isinstance(a, Effects) else substitute(a, types, effects)
            for a in t.args
        ])
    if isinstance(t, TRecord):
        return TRecord({k: substitute(v, types, effects) for k, v in t.fields.items()})
    if isinstance(t, TFun):
        return TFun(
            [substitute(p, types, effects) for p in t.params],
            substitute(t.result, types, effects),
            substitute_effects(t.effects, effects),
        )
    return t


def substitute_effects(given, effects):
    passed, held, metas = set(given.passed), set(), list(given.metas)
    for item in given.held:
        if item in effects:
            held |= effects[item].held | effects[item].passed
            metas += effects[item].metas
        else:
            held.add(item)
    return Effects(passed, held, metas)


def show(t):
    t = prune(t)
    if isinstance(t, TVar):
        if t.allowed is None:
            return "an unknown type"
        return "integer" if "integer" in t.allowed else " or ".join(sorted(t.allowed))
    if isinstance(t, TRigid):
        return t.name
    if isinstance(t, TCon):
        name = t.name.rsplit(".", 1)[-1]
        args = [a for a in t.args if not isinstance(a, Effects)]
        return name + (f"<{', '.join(map(show, args))}>" if args else "")
    if isinstance(t, TRecord):
        return "{ " + ", ".join(f"{k}: {show(v)}" for k, v in t.fields.items()) + " }"
    uses = sorted(e.rsplit(".", 1)[-1] for e in t.effects.all())
    tail = f" uses {{{', '.join(uses)}}}" if uses else ""
    return f"({', '.join(map(show, t.params))}) => {show(t.result)}{tail}"
