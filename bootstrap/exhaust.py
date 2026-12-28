"""Which values do a list of patterns miss? (Maranget's usefulness algorithm.)

A pattern is None for "anything", or (constructor, arguments, siblings), where
siblings is every (name, arity) the type has.
"""


def useful(rows, vector):
    """A value matching `vector` that no row matches, as a list of patterns, or None."""
    if not vector:
        return None if rows else []
    head, rest = vector[0], vector[1:]
    if head is not None:
        name, args, siblings = head
        found = useful(specialise(rows, name, len(args)), list(args) + rest)
        return None if found is None else [(name, found[: len(args)], siblings)] + found[len(args) :]
    seen = {row[0][0] for row in rows if row[0] is not None}
    siblings = next((row[0][2] for row in rows if row[0] is not None), None)
    if siblings and len(seen) == len(siblings):
        for name, arity in siblings:
            found = useful(specialise(rows, name, arity), [None] * arity + rest)
            if found is not None:
                return [(name, found[:arity], siblings)] + found[arity:]
        return None
    found = useful([row[1:] for row in rows if row[0] is None], rest)
    if found is None:
        return None
    missing = None
    if siblings:
        name, arity = next(s for s in siblings if s[0] not in seen)
        missing = (name, [None] * arity, siblings)
    return [missing] + found


def specialise(rows, name, arity):
    result = []
    for row in rows:
        if row[0] is None:
            result.append([None] * arity + row[1:])
        elif row[0][0] == name:
            result.append(list(row[0][1]) + row[1:])
    return result


def render(pattern):
    if pattern is None:
        return "_"
    name, args, _ = pattern
    if name == "::":
        return f"[{render(args[0])}, ...{render(args[1])}]"
    return name + (f"({', '.join(map(render, args))})" if args else "")
