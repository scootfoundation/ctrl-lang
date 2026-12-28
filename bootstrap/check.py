"""Type, effect and exhaustiveness checking.

The checker leaves on each node what the code generator needs: its type, how a
name or call resolves, and where a function value has to be adapted to take its
handlers differently.
"""
import syntax as s
import typesys as t
from declarations import OPTION, UNSUPPORTED_CASES, ValueInfo, declare, parameters
from errors import CompileError
from exhaust import render, useful

INT_MIN, INT_MAX = -(2**63), 2**63 - 1
BUILTINS = (
    "length byteAt slice join toString toNumber truncate "
    "emptyMap get set remove keys sum contains"
).split()


class Local:
    def __init__(self, name, type_, mutable, depth):
        self.name, self.type, self.mutable, self.depth = name, type_, mutable, depth


class Fixed:
    """Effects that have handlers here: a function's own, or a `try`'s."""

    def __init__(self, items):
        self.items = set(items)


class Open:
    """A lambda being checked, collecting what it performs."""

    def __init__(self):
        self.performed = {}  # effect -> first line


class Body:
    """What is true while checking one top-level declaration."""

    def __init__(self, scope, name):
        self.scope, self.name = scope, name
        self.locals = [{}]
        self.frames = []
        self.returns = []
        self.resume = None  # (answer type, clause type), "final" or None
        self.depth = 0  # how many lambdas we are inside
        self.variables = []
        self.literals = []
        self.later = []

    def fail(self, line, message):
        raise CompileError(self.scope.path, line, message)

    def var(self, allowed=None):
        found = t.TVar(allowed)
        self.variables.append(found)
        return found

    def find(self, name):
        for frame in reversed(self.locals):
            if name in frame:
                return frame[name]
        return None

    def bind(self, line, name, type_, mutable=False):
        if self.find(name):
            self.fail(line, f"{name} is already bound")
        self.locals[-1][name] = found = Local(name, type_, mutable, self.depth)
        return found

    def require(self, line, effects):
        for effect in sorted(effects):
            for frame in reversed(self.frames):
                if isinstance(frame, Open):
                    frame.performed.setdefault(effect, line)
                    break
                if effect in frame.items:
                    break
            else:
                self.fail(line, f"{self.name} does not say it uses {effect.rsplit('.', 1)[-1]}")


class Checker:
    def __init__(self, modules):
        self.modules = modules
        self.scopes = {}
        self.unions = {}

    def run(self):
        for module in self.modules:
            scope = self.scopes[module.name] = declare(module, self.scopes)
            self.unions.update({info.id: info for info in scope.own["types"].values() if info.cases})
            for info in scope.own["values"].values():
                self.check_value(info)
        main = self.scopes["main"]
        self.check_main(main)
        return self.scopes

    def check_main(self, scope):
        info = scope.own["values"].get("main")
        if info is None:
            scope.fail(scope.module.line, "main is not defined")
        signature = info.type
        if not (info.is_function and not signature.params and signature.result is t.VOID):
            scope.fail(info.decl.line, "main has the type () => void")
        external = {
            effect.id for s_ in self.scopes.values() for effect in s_.effects.values() if effect.external
        }
        for effect in sorted(signature.effects.passed - external):
            scope.fail(info.decl.line, f"nothing handles {effect.rsplit('.', 1)[-1]}")

    # Declarations

    def check_value(self, info):
        decl = info.decl
        if getattr(decl, "checked", False):
            return
        body = Body(info.scope, decl.name)
        if info.is_function:
            signature, value = info.type, decl.value
            if len(value.params) != len(signature.params):
                body.fail(value.line, f"the type line has {len(signature.params)} parameters")
            body.frames.append(Fixed(signature.effects.all()))
            for name, type_ in zip(value.params, signature.params):
                body.bind(value.line, name, type_)
            self.function_body(body, value.body, signature.result)
            value.type, value.passed = signature, sorted(signature.effects.passed)
        else:
            if info.busy:
                body.fail(decl.line, f"{decl.name} is defined by itself")
            info.busy = True
            body.frames.append(Fixed(()))
            expected = info.type
            found = self.expr(body, decl.value, expected)
            info.type = expected if expected is not None else found
            info.busy = False
        self.finish(body)
        decl.checked = True

    def finish(self, body):
        """Choose the types nothing decided, then check what depended on them."""
        for var in body.variables:
            found = t.prune(var)
            if isinstance(found, t.TVar):
                if found.allowed is None:
                    found.ref = t.VOID
                else:
                    found.ref = t.BASIC["integer" if "integer" in found.allowed else sorted(found.allowed)[0]]
        for node in body.literals:
            if t.prune(node.type).name == "integer" and not INT_MIN <= node.value <= INT_MAX:
                body.fail(node.line, f"{node.value} does not fit in an integer")
        for action in body.later:
            action()

    # Statements

    def function_body(self, body, code, result):
        """The body of a function, lambda or clause, giving `result`."""
        body.returns.append(result)
        if isinstance(code, s.Block):
            if not self.block(body, code):
                if isinstance(t.prune(result), t.TVar) and t.prune(result).allowed is None:
                    t.unify(result, t.VOID)
                found = t.prune(result)
                if not (isinstance(found, t.TCon) and found.name == "void"):
                    body.fail(code.line, "does not return on every path")
        else:
            self.expr(body, code, result)
        body.returns.pop()

    def block(self, body, block):
        """Check the statements. True if every path returns or stops."""
        body.locals.append({})
        done = False
        for statement in block.statements:
            done = self.statement(body, statement) or done
        body.locals.pop()
        block.returns = done
        return done

    def statement(self, body, node):
        if isinstance(node, s.Let):
            self.let(body, node)
            return False
        if isinstance(node, s.Return):
            wanted = body.returns[-1]
            if node.value is None:
                if not t.unify(wanted, t.VOID):
                    body.fail(node.line, f"expected {t.show(wanted)}")
            else:
                self.expr(body, node.value, wanted)
            return True
        if isinstance(node, s.If):
            self.expr(body, node.condition, t.BOOLEAN)
            then = self.block(body, node.then)
            if node.otherwise is None:
                return False
            if isinstance(node.otherwise, s.If):
                return self.statement(body, node.otherwise) and then
            return self.block(body, node.otherwise) and then
        if isinstance(node, s.ExprStmt):
            if isinstance(node.value, s.Match):
                found = self.match(body, node.value, None, discard=True)
                node.value.type = found
            else:
                found = self.expr(body, node.value)
            return t.is_never(found)
        return self.try_(body, node)

    def let(self, body, node):
        existing = body.find(node.name)
        if existing and not node.mutable and existing.mutable:
            if existing.depth != body.depth:
                body.fail(node.line, f"{node.name} can only be assigned by the function that declares it")
            self.expr(body, node.value, existing.type)
            node.assigns = True
            return
        if existing:
            body.fail(node.line, f"{node.name} is already bound")
        found = self.expr(body, node.value)
        if t.is_never(found):
            found = body.var()
        body.bind(node.line, node.name, found, node.mutable)
        node.type, node.assigns = found, False

    # Handlers

    def try_(self, body, node):
        scope, result = body.scope, body.returns[-1]
        handled, covered = {}, set()
        for clause in node.clauses:
            effect = scope.effects.get(clause.effect)
            if effect is None:
                body.fail(clause.line, f"{clause.effect} is not defined")
            operation = effect.operations.get(clause.op)
            if operation is None:
                body.fail(clause.line, f"{clause.effect} has no operation {clause.op}")
            if (effect.id, operation.name) in covered:
                body.fail(clause.line, f"{clause.effect}.{clause.op} already has a clause")
            covered.add((effect.id, operation.name))
            handled[effect.id] = effect
            clause.effect_info, clause.operation = effect, operation
        for effect in handled.values():
            for name in effect.operations:
                if (effect.id, name) not in covered:
                    body.fail(node.handle_line, f"no clause for {effect.decl.name}.{name}")
        node.handled = [handled[key] for key in sorted(handled)]

        body.frames.append(Fixed(handled))
        done = self.block(body, node.block)
        found = t.prune(result)
        if not done and not (isinstance(found, t.TCon) and found.name == "void"):
            if isinstance(found, t.TVar) and found.allowed is None:
                t.unify(found, t.VOID)
            else:
                body.fail(node.block.line, "does not return on every path")
        body.frames.pop()

        for clause in node.clauses:
            self.clause(body, clause, result)
        return True

    def clause(self, body, clause, result):
        function, operation = clause.function, clause.operation
        if len(function.params) != len(operation.params):
            body.fail(clause.line, f"{clause.effect}.{clause.op} takes {len(operation.params)} arguments")
        outer = body.resume
        body.resume = "final" if operation.kind == "final" else (operation.result, result)
        body.locals.append({})
        for name, type_ in zip(function.params, operation.params):
            body.bind(function.line, name, type_)
        self.function_body(body, function.body, result)
        if operation.kind != "final":
            self.check_tails(body, clause, function.body, result)
        body.locals.pop()
        body.resume = outer

    def check_tails(self, body, clause, code, result):
        """A query or mutation clause calls `resume` last, on every path."""
        message = "a query or mutation clause must end by calling resume"
        later = "work after resume is not supported yet"

        def calls_resume(node):
            if isinstance(node, s.Call) and isinstance(node.function, s.Resume):
                return True
            if isinstance(node, s.Lambda):
                return False
            return any(calls_resume(child) for child in children(node))

        def tail(node):
            if isinstance(node, s.Call) and isinstance(node.function, s.Resume):
                for argument in node.args:
                    if calls_resume(argument):
                        body.fail(argument.line, later)
            elif isinstance(node, s.Match):
                if calls_resume(node.subject):
                    body.fail(node.line, later)
                for arm in node.arms:
                    if isinstance(arm.body, s.Block):
                        block(arm.body, False)
                    else:
                        tail(arm.body)
            elif not t.is_never(node.type):
                body.fail(node.line, message)

        def block(node, is_tail):
            """`is_tail`: falling off the end of this block ends the clause."""
            for position, statement in enumerate(node.statements):
                last = position == len(node.statements) - 1
                if isinstance(statement, s.Return):
                    if statement.value is None:
                        body.fail(statement.line, message)
                    tail(statement.value)
                elif isinstance(statement, s.If):
                    conditional(statement, is_tail and last)
                elif isinstance(statement, s.ExprStmt) and isinstance(statement.value, s.Match):
                    match = statement.value
                    for arm in match.arms:
                        if isinstance(arm.body, s.Block):
                            block(arm.body, is_tail and last)
                        elif is_tail and last:
                            tail(arm.body)
                        elif calls_resume(arm.body):
                            body.fail(node.statements[position if last else position + 1].line, later)
                elif isinstance(statement, s.ExprStmt) and is_tail and last:
                    tail(statement.value)
                elif calls_resume(statement):
                    at = node.statements[position + 1] if not last else statement
                    body.fail(at.line, later)
            if is_tail and not node.returns:
                ending = node.statements[-1] if node.statements else None
                if not isinstance(ending, (s.ExprStmt, s.If)):
                    body.fail(clause.line, message)

        def conditional(node, is_tail):
            if calls_resume(node.condition):
                body.fail(node.line, later)
            block(node.then, is_tail)
            if isinstance(node.otherwise, s.If):
                conditional(node.otherwise, is_tail)
            elif node.otherwise is not None:
                block(node.otherwise, is_tail)
            elif is_tail:
                body.fail(node.line, message)

        if isinstance(code, s.Block):
            block(code, True)
        else:
            tail(code)

    # Expressions

    def expr(self, body, node, expected=None):
        """Check an expression, adapting it to `expected`. Returns its type."""
        found = getattr(self, "expr_" + type(node).__name__)(body, node, expected)
        node.type = found
        node.coerce = None
        if expected is not None and found is not expected:
            self.fit(body, node, found, expected)
            return expected if not t.is_never(found) else found
        return found

    def fit(self, body, node, found, expected):
        if t.is_never(found):
            return
        have, want = t.prune(found), t.prune(expected)
        if isinstance(have, t.TFun) and isinstance(want, t.TFun):
            # A function can be used where one that uses more is wanted.
            if (
                len(have.params) == len(want.params)
                and all(t.unify(a, b) for a, b in zip(have.params, want.params))
                and t.unify(have.result, want.result)
            ):
                if not t.absorb(have.effects, want.effects):
                    uses = want.effects.all()
                    what = "nothing" if not uses else "only " + ", ".join(sorted(e.split(".")[-1] for e in uses))
                    body.fail(node.line, f"expected a function that uses {what}")
                if have.effects.passed != want.effects.passed:
                    node.coerce = (have, want)
                return
        elif t.unify(found, expected):
            return
        body.fail(node.line, f"expected {t.show(expected)}")

    def expr_Int(self, body, node, expected):
        body.literals.append(node)
        return body.var(t.NUMERIC)

    def expr_Num(self, body, node, expected):
        return t.NUMBER

    def expr_Str(self, body, node, expected):
        return t.STRING

    def expr_Bool(self, body, node, expected):
        return t.BOOLEAN

    def expr_Var(self, body, node, expected):
        local = body.find(node.name)
        if local:
            node.kind = "local"
            return local.type
        info = body.scope.values.get(node.name)
        if info is None:
            if node.name in BUILTINS:
                body.fail(node.line, f"{node.name} can only be called")
            body.fail(node.line, f"{node.name} is not defined")
        node.kind, node.info = "global", info
        if info.type is None:
            self.check_value(info)
        elif not info.is_function and info.busy:
            body.fail(node.line, f"{info.name} is defined by itself")
        return self.instantiate(body, info)

    def instantiate(self, body, info):
        if not info.type_params and not info.effect_params:
            return info.type
        types = {name: body.var() for name in info.type_params}
        effects = {name: t.Effects(metas=[t.EVar()]) for name in info.effect_params}
        return t.substitute(info.type, types, effects)

    def expr_Resume(self, body, node, expected):
        if body.resume is None:
            body.fail(node.line, "resume is only available in a handler clause")
        if body.resume == "final":
            body.fail(node.line, "a final operation has no resume")
        body.fail(node.line, "storing resume is not supported yet")

    def expr_Call(self, body, node, expected):
        function = node.function
        if isinstance(function, s.Resume):
            return self.resume_call(body, node)
        if isinstance(function, s.Var) and not body.find(function.name):
            if function.name not in body.scope.values and function.name in BUILTINS:
                node.mode, node.builtin = "builtin", function.name
                return self.builtin(body, node, expected)
        found = t.prune(self.expr(body, function))
        if not isinstance(found, t.TFun):
            name = function.name if isinstance(function, s.Var) else "this"
            if isinstance(found, t.TVar) and found.allowed is None:
                body.fail(node.line, "cannot tell the type of this function here")
            body.fail(node.line, f"{name} is not a function")
        name = function.name if isinstance(function, s.Var) else "this function"
        self.arguments(body, node, name, found.params)
        body.require(node.line, found.effects.all())
        direct = isinstance(function, s.Var) and function.kind == "global" and function.info.is_function
        node.mode = "direct" if direct else "closure"
        node.passed = sorted(found.effects.passed)
        node.effectful = found.effects
        return found.result

    def arguments(self, body, node, name, params):
        if len(node.args) != len(params):
            body.fail(node.line, f"{name} takes {len(params)} argument{'' if len(params) == 1 else 's'}")
        for argument, param in zip(node.args, params):
            self.expr(body, argument, param)

    def resume_call(self, body, node):
        if body.resume is None:
            body.fail(node.line, "resume is only available in a handler clause")
        if body.resume == "final":
            body.fail(node.line, "a final operation has no resume")
        answer, result = body.resume
        node.mode = "resume"
        wants = 0 if t.prune(answer) is t.VOID else 1
        if len(node.args) != wants:
            body.fail(node.line, f"resume takes {wants} argument{'' if wants == 1 else 's'}")
        if wants:
            saved, body.resume = body.resume, None
            self.expr(body, node.args[0], answer)
            body.resume = saved
        return result

    def builtin(self, body, node, expected):
        name = node.builtin
        counts = dict(length=1, byteAt=2, slice=3, join=2, toString=1, toNumber=1, truncate=1,
                      emptyMap=0, get=2, set=3, remove=2, keys=1, sum=1, contains=2)
        if len(node.args) != counts[name]:
            body.fail(node.line, f"{name} takes {counts[name]} argument{'' if counts[name] == 1 else 's'}")
        args = node.args

        def check(index, type_):
            self.expr(body, args[index], type_)
            return type_

        def constrained(index, type_, allowed, what):
            if not t.unify(type_, body.var(allowed)):
                body.fail(args[index].line, f"{what} needs {', '.join(sorted(allowed))}")

        if name == "length":
            found = t.prune(self.expr(body, args[0]))
            if not (isinstance(found, t.TCon) and found.name == "string"):
                if not t.unify(found, t.TCon("List", [body.var()])):
                    body.fail(node.line, "length needs a list or a string")
            node.of = found
            return t.INTEGER
        if name == "byteAt":
            check(0, t.STRING), check(1, t.INTEGER)
            return t.INTEGER
        if name == "slice":
            check(0, t.STRING), check(1, t.INTEGER), check(2, t.INTEGER)
            return t.STRING
        if name == "join":
            check(0, t.TCon("List", [t.STRING])), check(1, t.STRING)
            return t.STRING
        if name == "toString":
            found = self.expr(body, args[0])
            constrained(0, found, t.NUMERIC, "toString")
            node.of = found
            return t.STRING
        if name == "toNumber":
            check(0, t.INTEGER)
            return t.NUMBER
        if name == "truncate":
            check(0, t.NUMBER)
            return t.INTEGER
        if name == "emptyMap":
            return t.TCon("Map", [body.var(t.KEYS), body.var()])
        if name == "set":
            found = t.prune(self.expr(body, args[0], expected))
            if isinstance(found, t.TCon) and found.name == "List":
                node.of = found
                check(1, t.INTEGER), check(2, found.args[0])
                return found
            if not (isinstance(found, t.TCon) and found.name == "Map"):
                body.fail(node.line, "cannot tell whether set is given a list or a map")
            node.of = found
            check(1, found.args[0]), check(2, found.args[1])
            return found
        if name in ("get", "remove", "keys"):
            key, value = body.var(t.KEYS), body.var()
            table = t.TCon("Map", [key, value])
            node.of = check(0, table)
            if name == "keys":
                return t.TCon("List", [key])
            check(1, key)
            return table if name == "remove" else t.TCon("Option", [value])
        item = body.var(t.NUMERIC if name == "sum" else t.COMPARABLE)
        found = self.expr(body, args[0])
        if not t.unify(found, t.TCon("List", [item])):
            allowed = "integer or number" if name == "sum" else "integer, number, boolean or string"
            body.fail(node.line, f"{name} needs {allowed} values in a list")
        node.of = item
        if name == "sum":
            return item
        check(1, item)
        return t.BOOLEAN

    def expr_Construct(self, body, node, expected):
        case = body.scope.cases.get(node.name)
        if case is None:
            if node.name in UNSUPPORTED_CASES:
                body.fail(node.line, f"{node.name} is not supported yet")
            body.fail(node.line, f"{node.name} is not defined")
        union, fields = self.case_type(body, case)
        node.case = case
        if node.args is None:
            node.is_function = bool(fields)
            return t.TFun(fields, union, t.PURE) if fields else union
        node.is_function = False
        if len(node.args) != len(fields) or not fields:
            count = len(fields)
            body.fail(node.line, f"{node.name} takes {count} value{'' if count == 1 else 's'}")
        # Fill in the union's parameters from what is wanted before looking inside.
        if expected is not None:
            t.unify(union, expected)
        for argument, type_ in zip(node.args, fields):
            self.expr(body, argument, type_)
        return union

    def case_type(self, body, case):
        """The union type a case belongs to, and its fields, for one use."""
        union = case.union
        if union is OPTION:
            item = body.var()
            return t.TCon("Option", [item]), [item][: len(case.fields)]
        kinds = union.kinds or [False] * len(union.params)
        types = {p: body.var() for p, effect in zip(union.params, kinds) if not effect}
        effects = {p: t.Effects(metas=[t.EVar()]) for p, effect in zip(union.params, kinds) if effect}
        args = [effects[p] if effect else types[p] for p, effect in zip(union.params, kinds)]
        fields = [t.substitute(f, types, effects) for f in case.fields]
        return t.TCon(union.id, args), fields

    def expr_Perform(self, body, node, expected):
        effect = body.scope.effects.get(node.effect)
        if effect is None:
            body.fail(node.line, f"{node.effect} is not defined")
        operation = effect.operations.get(node.op)
        if operation is None:
            body.fail(node.line, f"{node.effect} has no operation {node.op}")
        self.arguments(body, node, f"{node.effect}.{node.op}", operation.params)
        body.require(node.line, [effect.id])
        node.effect_info, node.operation = effect, operation
        return operation.result

    def expr_Field(self, body, node, expected):
        found = t.prune(self.expr(body, node.record))
        if isinstance(found, t.TVar) and found.allowed is None:
            body.fail(node.line, "cannot tell the type of this record here")
        if not isinstance(found, t.TRecord) or node.name not in found.fields:
            body.fail(node.line, f"no field {node.name}")
        node.offset = list(found.fields).index(node.name)
        return found.fields[node.name]

    def expr_Index(self, body, node, expected):
        item = body.var()
        self.expr(body, node.list, t.TCon("List", [item]))
        self.expr(body, node.index, t.INTEGER)
        return item

    def expr_Record(self, body, node, expected):
        names = [name for _, name, _ in node.items]
        for line, name, _ in node.items:
            if names.count(name) > 1:
                body.fail(line, f"{name} is given twice")
        wanted = t.prune(expected) if expected is not None else None
        wanted = wanted if isinstance(wanted, t.TRecord) else None
        if node.spread is not None:
            base = t.prune(self.expr(body, node.spread, wanted))
            if not isinstance(base, t.TRecord):
                body.fail(node.line, "only a record can be copied with ...")
            for line, name, value in node.items:
                if name not in base.fields:
                    body.fail(line, f"no field {name}")
                self.expr(body, value, base.fields[name])
            node.layout = list(base.fields)
            return base
        if wanted:
            for name in wanted.fields:
                if name not in names:
                    body.fail(node.line, f"missing field {name}")
        fields = {}
        for line, name, value in node.items:
            if wanted and name not in wanted.fields:
                body.fail(line, f"no field {name}")
            type_ = wanted.fields[name] if wanted else None
            found = self.expr(body, value, type_)
            fields[name] = type_ or found
        node.layout = sorted(fields)
        return t.TRecord(fields)

    def expr_ListLit(self, body, node, expected):
        wanted = t.prune(expected) if expected is not None else None
        if isinstance(wanted, t.TCon) and wanted.name == "List":
            item = wanted.args[0]
        else:
            item = None
        result = t.TCon("List", [item if item is not None else body.var()])
        item = result.args[0]
        for spread, value in node.items:
            self.expr(body, value, result if spread else item)
        return result

    def expr_Lambda(self, body, node, expected):
        wanted = t.prune(expected) if expected is not None else None
        if not isinstance(wanted, t.TFun):
            wanted = None
        if wanted and len(node.params) != len(wanted.params):
            body.fail(node.line, f"expected a function of {len(wanted.params)} arguments")
        params = wanted.params if wanted else [body.var() for _ in node.params]
        result = wanted.result if wanted else body.var()
        frame = Open()
        body.frames.append(frame)
        body.locals.append({})
        body.depth += 1
        outer_resume, body.resume = body.resume, None
        for name, type_ in zip(node.params, params):
            body.bind(node.line, name, type_)
        self.function_body(body, node.body, result)
        body.resume = outer_resume
        body.depth -= 1
        body.locals.pop()
        body.frames.pop()

        performed = set(frame.performed)
        if wanted:
            passed = wanted.effects.passed
            extra = performed - passed - wanted.effects.held
            if extra and not t.absorb(t.Effects(held=extra), wanted.effects):
                uses = wanted.effects.all()
                what = "nothing" if not uses else "only " + ", ".join(sorted(e.split(".")[-1] for e in uses))
                body.fail(node.line, f"expected a function that uses {what}")
            found = wanted
        else:
            effect_ids = {e for e in performed if "." in e}
            passed = frozenset(effect_ids)
            found = t.TFun(params, result, t.Effects(passed, performed - effect_ids))
        # What it did not ask its caller for, it takes from where it is written.
        for effect, line in sorted(frame.performed.items()):
            if effect not in passed:
                body.require(line, [effect])
        node.passed = sorted(passed)
        return found

    def expr_Binary(self, body, node, expected):
        op = node.op
        if op in ("&&", "||"):
            self.expr(body, node.left, t.BOOLEAN)
            self.expr(body, node.right, t.BOOLEAN)
            node.operand = t.BOOLEAN
            return t.BOOLEAN
        if op in ("==", "!="):
            allowed = t.COMPARABLE
        elif op == "+":
            allowed = t.ADDABLE
        elif op == "%":
            allowed = frozenset({"integer"})
        else:
            allowed = t.NUMERIC
        found = self.expr(body, node.left)
        plain = op in ("==", "!=") and self.plain_union(found)
        operand = found if plain else body.var(allowed)
        if not plain and not t.unify(operand, found):
            names = sorted(allowed)
            what = names[0] if len(names) == 1 else ", ".join(names[:-1]) + " or " + names[-1]
            body.fail(node.line, f"{op} needs {what}")
        self.expr(body, node.right, operand)
        node.operand = operand
        return t.BOOLEAN if op in ("==", "!=", "<", "<=", ">", ">=") else operand

    def plain_union(self, type_):
        """A union in which no case has fields, whose values can be compared."""
        found = t.prune(type_)
        info = self.unions.get(found.name) if isinstance(found, t.TCon) else None
        return info is not None and not any(case.fields for case in info.cases)

    def expr_Unary(self, body, node, expected):
        if node.op == "!":
            self.expr(body, node.operand, t.BOOLEAN)
            return t.BOOLEAN
        if isinstance(node.operand, s.Int):
            # `-9223372036854775808` is one literal.
            node.operand.value = -node.operand.value
            node.op = "literal"
            return self.expr(body, node.operand, None)
        operand = body.var(t.NUMERIC)
        self.expr(body, node.operand, operand)
        return operand

    def expr_Match(self, body, node, expected):
        return self.match(body, node, expected)

    def match(self, body, node, expected, discard=False):
        subject = self.expr(body, node.subject)
        result = expected if expected is not None else (None if discard else body.var())
        rows, stops = [], True
        for arm in node.arms:
            body.locals.append({})
            shape = self.pattern(body, arm.pattern, subject)
            rows.append((arm, shape))
            if isinstance(arm.body, s.Block):
                done = self.block(body, arm.body)
                if not done:
                    stops = False
                    if result is not None and not t.unify(result, t.VOID):
                        body.fail(arm.line, f"expected {t.show(result)}")
            else:
                found = self.expr(body, arm.body, result)
                if not t.is_never(found):
                    stops = False
            body.locals.pop()

        def exhaustive(rows=rows, line=node.line):
            seen = []
            for arm, shape in rows:
                if useful(seen, [shape]) is None:
                    body.fail(arm.line, "this arm can never run")
                seen.append([shape])
            missing = useful(seen, [None])
            if missing is not None:
                body.fail(line, f"not covered: {render(missing[0])}")

        exhaustive()
        if stops:
            return t.NEVER
        return result if result is not None else t.VOID

    def pattern(self, body, node, type_):
        """Bind the pattern's names and return its shape for the coverage check."""
        if isinstance(node, s.PWild):
            return None
        if isinstance(node, s.PName):
            body.bind(node.line, node.name, type_)
            return None
        if isinstance(node, (s.PNil, s.PCons)):
            item = body.var()
            if not t.unify(type_, t.TCon("List", [item])):
                body.fail(node.line, f"expected {t.show(type_)}, not a list")
            siblings = (("[]", 0), ("::", 2))
            if isinstance(node, s.PNil):
                return ("[]", [], siblings)
            head = self.pattern(body, node.head, item)
            tail = self.pattern(body, node.tail, type_)
            return ("::", [head, tail], siblings)
        case = body.scope.cases.get(node.name)
        found = t.prune(type_)
        if case is None:
            body.fail(node.line, f"{node.name} is not defined")
        union, fields = self.case_type(body, case)
        if not t.unify(union, found):
            body.fail(node.line, f"{node.name} is not a case of {t.show(found).split('<')[0]}")
        if len(node.args) != len(fields):
            count = len(fields)
            body.fail(node.line, f"{node.name} takes {count} value{'' if count == 1 else 's'}")
        node.case = case
        siblings = tuple((c.name, len(c.fields)) for c in case.union.cases)
        return (case.name, [self.pattern(body, a, f) for a, f in zip(node.args, fields)], siblings)


def children(node):
    """The nodes directly inside a node."""
    for name in node.fields:
        value = getattr(node, name)
        if isinstance(value, s.Node):
            yield value
        elif isinstance(value, list):
            for item in value:
                if isinstance(item, s.Node):
                    yield item
                elif isinstance(item, tuple):
                    yield from (part for part in item if isinstance(part, s.Node))


def check(modules):
    return Checker(modules).run()
