"""LLVM IR, as text, from a checked program.

Every value is an i64. Functions use `tailcc`, so a call in tail position is a
guaranteed tail call. A function value points to a block holding its code and
what it captured. A handler is a block of one function value per operation,
passed as an argument to whoever performs the effect. A `final` operation sets
`ctrl_unwinding`, and each call that might have done so checks it and returns.
"""
import syntax as s
import typesys as t
from check import children
from errors import CompileError

RUNTIME = {
    "ctrl_alloc": 1, "ctrl_string_length": 1, "ctrl_string_byte_at": 2, "ctrl_string_slice": 3,
    "ctrl_string_concat": 2, "ctrl_string_equal": 2, "ctrl_string_join": 2,
    "ctrl_integer_to_string": 1, "ctrl_number_to_string": 1, "ctrl_number_literal": 1,
    "ctrl_truncate": 1,
    "ctrl_list_length": 1, "ctrl_list_get": 2, "ctrl_list_set": 3, "ctrl_list_append": 2,
    "ctrl_list_concat": 2, "ctrl_list_tail": 1, "ctrl_list_contains": 3,
    "ctrl_list_sum_integer": 1, "ctrl_list_sum_number": 1,
    "ctrl_map_get": 3, "ctrl_map_set": 4, "ctrl_map_remove": 3, "ctrl_map_keys": 1,
    "ctrl_files_read": 1, "ctrl_files_write": 2, "ctrl_process_arguments": 0,
    "ctrl_process_print": 1, "ctrl_process_exit": 1,
}
EXTERNAL = {
    ("system.Files", "read"): "ctrl_files_read",
    ("system.Files", "write"): "ctrl_files_write",
    ("system.Process", "arguments"): "ctrl_process_arguments",
    ("system.Process", "print"): "ctrl_process_print",
    ("system.Process", "exit"): "ctrl_process_exit",
}
OVERFLOWING = {"+": "sadd", "-": "ssub", "*": "smul"}
INTEGER_COMPARE = {"==": "eq", "!=": "ne", "<": "slt", "<=": "sle", ">": "sgt", ">=": "sge"}
NUMBER_COMPARE = {"==": "oeq", "!=": "une", "<": "olt", "<=": "ole", ">": "ogt", ">=": "oge"}


def symbol(name):
    return f'@"{name}"'


def address(name):
    return f"ptrtoint (ptr {symbol(name)} to i64)"


def parameters(names):
    return ", ".join(f"i64 {name}" for name in names)


def type_name(type_):
    return t.prune(type_).name


def equality_kind(type_):
    return {"number": "1", "string": "2"}.get(type_name(type_), "0")


def free_names(node, found):
    if isinstance(node, s.Var) and getattr(node, "kind", None) == "local":
        found.add(node.name)
    if isinstance(node, s.Let) and node.assigns:
        found.add(node.name)
    for child in children(node):
        free_names(child, found)
    return found


def has_try(node):
    return isinstance(node, s.Try) or any(has_try(child) for child in children(node))


class Program:
    def __init__(self, scopes):
        self.scopes = scopes
        self.globals = []
        self.functions = []
        self.strings = {}
        self.made = set()
        self.counter = 0

    def fresh(self, prefix):
        self.counter += 1
        return f"{prefix}.{self.counter}"

    def string(self, text):
        data = text.encode()
        if data not in self.strings:
            name = f"str.{len(self.strings)}"
            escaped = "".join(chr(b) if 32 <= b < 127 and b not in (34, 92) else f"\\{b:02X}" for b in data)
            self.globals.append(
                f"{symbol(name)} = private constant {{ i64, [{len(data) + 1} x i8] }} "
                f'{{ i64 {len(data)}, [{len(data) + 1} x i8] c"{escaped}\\00" }}'
            )
            self.strings[data] = name
        return address(self.strings[data])

    def cell(self, name, words):
        """A constant block of words, such as a function value with no captures."""
        if name not in self.made:
            self.made.add(name)
            body = ", ".join(f"i64 {word}" for word in words)
            self.globals.append(f"{symbol(name)} = private constant [{len(words)} x i64] [{body}]")
        return address(name)

    def define(self, name, params, body):
        lines = "\n".join(body)
        self.functions.append(
            f"define internal tailcc i64 {symbol(name)}({parameters(params)}) {{\nentry:\n{lines}\n}}\n"
        )

    def nullary(self, tag):
        return self.cell(f"case.{tag}", [str(tag)])

    def function_value(self, info):
        """A top-level function used as a value: it ignores its block."""
        name = f"{info.id}$value"
        if name not in self.made:
            signature = info.type
            count = len(signature.effects.passed) + len(signature.params)
            args = [f"%a{i}" for i in range(count)]
            self.define(name, ["%env"] + args, [
                f"  %r = musttail call tailcc i64 {symbol(info.id)}({parameters(args)})",
                "  ret i64 %r",
            ])
            self.made.add(name)
        return self.cell(f"{info.id}$cell", [address(name)])

    def case_value(self, tag, arity):
        name = f"case{tag}of{arity}$value"
        if name not in self.made:
            self.made.add(name)
            args = [f"%a{i}" for i in range(arity)]
            body = [f"  %v = call i64 @ctrl_alloc(i64 {8 * (arity + 1)})", "  %p = inttoptr i64 %v to ptr",
                    f"  store i64 {tag}, ptr %p"]
            for i, arg in enumerate(args):
                body += [f"  %f{i} = getelementptr i64, ptr %p, i64 {i + 1}", f"  store i64 {arg}, ptr %f{i}"]
            self.define(name, ["%env"] + args, body + ["  ret i64 %v"])
        return self.cell(f"case{tag}of{arity}$cell", [address(name)])

    def external_evidence(self, effect):
        """The handler the runtime gives `main` for an external effect."""
        words = ["0"]
        for operation in sorted(effect.operations.values(), key=lambda o: o.index):
            name = f"{effect.id}.{operation.name}$external"
            args = [f"%a{i}" for i in range(len(operation.params))]
            runtime = EXTERNAL[(effect.id, operation.name)]
            self.define(name, ["%env"] + args, [
                f"  %r = call i64 @{runtime}({parameters(args)})",
                "  ret i64 %r",
            ])
            words.append(self.cell(f"{name}$cell", [address(name)]))
        return self.cell(f"{effect.id}$handler", words)

    def emit(self):
        for scope in self.scopes.values():
            for info in scope.own["values"].values():
                self.declaration(info)

        main = self.scopes["main"].own["values"]["main"]
        effects = {e.id: e for scope in self.scopes.values() for e in scope.effects.values()}
        args = [self.external_evidence(effects[e]) for e in sorted(main.type.effects.passed)]
        entry = (
            "define void @ctrl_entry() {\n"
            f"  %r = call tailcc i64 {symbol(main.id)}({parameters(args)})\n"
            "  ret void\n}\n"
        )
        declarations = [f"declare i64 @{name}({', '.join(['i64'] * n)})" for name, n in RUNTIME.items()]
        declarations += [
            "declare void @ctrl_overflow() noreturn",
            "declare void @ctrl_divide_by_zero() noreturn",
            "@ctrl_unwinding = external global i64",
            "@ctrl_value = external global i64",
        ]
        declarations += [
            f"declare {{ i64, i1 }} @llvm.{op}.with.overflow.i64(i64, i64)" for op in OVERFLOWING.values()
        ]
        return "\n".join(declarations + [""] + self.globals + [""] + self.functions + [entry])

    def declaration(self, info):
        value = info.decl.value
        function = Function(self, info.scope, info.id, has_try(value))
        if info.is_function:
            signature = info.type
            evidence = []
            for effect in value.passed:
                function.evidence[effect] = name = function.temp("ev")
                evidence.append(name)
            args = []
            for name in value.params:
                function.names[name] = ("value", function.temp("arg"))
                args.append(function.names[name][1])
            assert len(args) == len(signature.params)
            function.body(value.body)
            function.finish(info.id, evidence + args)
        else:
            function.tail_expr(value)
            function.finish(info.id, [])


class Function:
    """Builds one LLVM function."""

    def __init__(self, program, scope, name, boxes):
        self.program, self.scope, self.name = program, scope, name
        self.boxes = boxes  # mutables live on the heap, so clauses can share them
        self.lines, self.slots = [], []
        self.counter = 0
        self.open = True  # the current block has no terminator yet
        self.unwinds = False
        self.names = {}  # name -> ("value" | "slot" | "box", operand)
        self.evidence = {}  # effect id -> operand

    # Instructions

    def temp(self, prefix="t"):
        self.counter += 1
        return f"%{prefix}{self.counter}"

    def emit(self, text):
        self.lines.append(f"  {text}")

    def value(self, text, prefix="t"):
        name = self.temp(prefix)
        self.emit(f"{name} = {text}")
        return name

    def label(self, name):
        self.lines.append(f"{name}:")
        self.open = True

    def labels(self, *prefixes):
        self.counter += 1
        return [f"{p}{self.counter}" for p in prefixes]

    def jump(self, target):
        if self.open:
            self.emit(f"br label %{target}")
            self.open = False

    def branch(self, condition, yes, no):
        self.emit(f"br i1 {condition}, label %{yes}, label %{no}")
        self.open = False

    def ret(self, operand):
        if self.open:
            self.emit(f"ret i64 {operand}")
            self.open = False

    def stop(self, instruction):
        """End the current block. Anything emitted afterwards is unreachable."""
        self.emit(instruction)
        self.open = False

    def resume_dead(self):
        if not self.open:
            (dead,) = self.labels("dead")
            self.label(dead)

    def runtime(self, name, *args):
        return self.value(f"call i64 @{name}({parameters(args)})")

    def pointer(self, operand):
        return self.value(f"inttoptr i64 {operand} to ptr")

    def at(self, block, index):
        return self.value(f"getelementptr i64, ptr {self.pointer(block)}, i64 {index}")

    def load(self, block, index=0):
        return self.value(f"load i64, ptr {self.at(block, index)}")

    def store(self, block, index, operand):
        self.emit(f"store i64 {operand}, ptr {self.at(block, index)}")

    def block_of(self, words):
        block = self.runtime("ctrl_alloc", str(8 * len(words)))
        for index, word in enumerate(words):
            self.store(block, index, word)
        return block

    def result_slot(self):
        slot = self.temp("slot")
        self.slots.append(f"  {slot} = alloca i64")
        return slot

    def check_unwinding(self):
        flag = self.value("load i64, ptr @ctrl_unwinding")
        set_ = self.value(f"icmp ne i64 {flag}, 0")
        (carry,) = self.labels("carry")
        self.branch(set_, "unwind", carry)
        self.label(carry)
        self.unwinds = True

    def finish(self, name, params):
        if self.open:
            self.emit("unreachable")
        if self.unwinds:
            self.lines += ["unwind:", "  ret i64 0"]
        self.program.define(name, params, self.slots + self.lines)

    # Calls

    def call(self, target, args, tail, effectful):
        if tail:
            result = self.value(f"musttail call tailcc i64 {target}({parameters(args)})")
            self.ret(result)
            return "0"
        result = self.value(f"call tailcc i64 {target}({parameters(args)})")
        if effectful:
            self.check_unwinding()
        return result

    def call_value(self, block, args, tail, effectful):
        code = self.pointer(self.load(block))
        return self.call(code, [block] + args, tail, effectful)

    # Closures

    def closure(self, prefix, params, passed, names, share, build):
        """A function value made here. `build(inner, args)` fills in its body."""
        inner = Function(self.program, self.scope, self.program.fresh(f"{self.name}${prefix}"), self.boxes)
        env = inner.temp("env")
        evidence, args = [], []
        for effect in passed:
            inner.evidence[effect] = name = inner.temp("ev")
            evidence.append(name)
        captured = []
        for name in sorted(names & set(self.names)):
            kind, operand = self.names[name]
            if not share and kind != "value":
                # A lambda takes a copy of what a mutable holds now.
                operand, kind = self.read(name), "value"
            captured.append((name, kind, operand))
        outer = [(effect, operand) for effect, operand in sorted(self.evidence.items()) if effect not in passed]
        index = 1
        for name, kind, _ in captured:
            inner.names[name] = (kind, inner.load(env, index))
            index += 1
        for effect, _ in outer:
            inner.evidence[effect] = inner.load(env, index)
            index += 1
        for name in params:
            args.append(inner.temp("arg"))
            inner.names[name] = ("value", args[-1])
        build(inner)
        inner.finish(inner.name, [env] + evidence + args)
        words = [address(inner.name)] + [o for _, _, o in captured] + [o for _, o in outer]
        if len(words) == 1:
            return self.program.cell(f"{inner.name}$cell", words)
        return self.block_of(words)

    def adapt(self, operand, have, want, line):
        """Make a function value take the handlers that `want` says it takes."""
        given, wanted = sorted(have.effects.passed), sorted(want.effects.passed)
        captured = [e for e in given if e not in wanted]
        for effect in captured:
            if effect not in self.evidence:
                raise CompileError(self.scope.path, line, f"{effect.split('.')[-1]} is not handled here")
        name = self.program.fresh("adapt")
        inner = Function(self.program, self.scope, name, False)
        env = inner.temp("env")
        evidence = {e: inner.temp("ev") for e in wanted}
        args = [inner.temp("arg") for _ in have.params]
        original = inner.load(env, 1)
        held = {e: inner.load(env, 2 + i) for i, e in enumerate(captured)}
        inner.call_value(original, [evidence.get(e) or held[e] for e in given] + args, True, False)
        inner.finish(name, [env] + [evidence[e] for e in wanted] + args)
        return self.block_of([address(name), operand] + [self.evidence[e] for e in captured])

    # Statements

    def body(self, code):
        """The body of a function: everything it emits ends by returning."""
        if isinstance(code, s.Block):
            self.block(code, True)
            self.ret("0")
        else:
            self.tail_expr(code)

    def tail_expr(self, node):
        self.ret(self.expr(node, True))

    def block(self, block, tail):
        """With `tail`, what the last statement gives is what the function returns."""
        saved = dict(self.names)
        for position, statement in enumerate(block.statements):
            self.resume_dead()
            self.statement(statement, tail and position == len(block.statements) - 1)
        self.names = saved

    def statement(self, node, tail):
        if isinstance(node, s.Let):
            self.let(node)
        elif isinstance(node, s.Return):
            if node.value is None:
                self.ret("0")
            else:
                self.tail_expr(node.value)
        elif isinstance(node, s.If):
            self.if_(node, tail)
        elif isinstance(node, s.ExprStmt):
            if tail:
                self.tail_expr(node.value)
            elif isinstance(node.value, s.Match):
                self.match(node.value, False)
            else:
                self.expr(node.value)
        else:
            self.try_(node)

    def let(self, node):
        operand = self.expr(node.value)
        if node.assigns:
            kind, where = self.names[node.name]
            if kind == "box":
                self.store(where, 0, operand)
            else:
                self.emit(f"store i64 {operand}, ptr {where}")
        elif not node.mutable:
            self.names[node.name] = ("value", operand)
        elif self.boxes:
            self.names[node.name] = ("box", self.block_of([operand]))
        else:
            slot = self.result_slot()
            self.emit(f"store i64 {operand}, ptr {slot}")
            self.names[node.name] = ("slot", slot)

    def read(self, name):
        kind, operand = self.names[name]
        if kind == "value":
            return operand
        if kind == "box":
            return self.load(operand)
        return self.value(f"load i64, ptr {operand}")

    def truth(self, operand):
        return self.value(f"icmp ne i64 {operand}, 0")

    def if_(self, node, tail):
        condition = self.truth(self.expr(node.condition))
        then, otherwise, done = self.labels("then", "else", "done")
        self.branch(condition, then, otherwise)
        self.label(then)
        self.block(node.then, tail)
        self.jump(done)
        self.label(otherwise)
        if isinstance(node.otherwise, s.If):
            self.if_(node.otherwise, tail)
        elif node.otherwise is not None:
            self.block(node.otherwise, tail)
        self.jump(done)
        self.label(done)

    def try_(self, node):
        """`try` is the last thing in a body, so its result is returned."""
        token = self.runtime("ctrl_alloc", "8")
        final = any(c.operation.kind == "final" for c in node.clauses)
        handlers = {}
        for effect in node.handled:
            clauses = sorted((c for c in node.clauses if c.effect_info is effect), key=lambda c: c.operation.index)
            values = []
            for clause in clauses:
                function = clause.function
                values.append(self.closure(
                    "clause", function.params, [], free_names(function.body, set()), True,
                    lambda inner, code=function.body: inner.body(code),
                ))
            handlers[effect.id] = self.block_of([token] + values)
        outer = dict(self.evidence)
        self.evidence.update(handlers)
        if not final:
            self.block(node.block, True)
            self.ret("0")
            self.evidence = outer
            return

        def build(inner):
            inner.block(node.block, True)
            inner.ret("0")

        block = self.closure("try", [], [], free_names(node.block, set()), True, build)
        self.evidence = outer
        result = self.call_value(block, [], False, False)
        flag = self.value("load i64, ptr @ctrl_unwinding")
        set_ = self.value(f"icmp ne i64 {flag}, 0")
        stopped, normal, caught = self.labels("stopped", "normal", "caught")
        self.branch(set_, stopped, normal)
        self.label(normal)
        self.ret(result)
        self.label(stopped)
        mine = self.value(f"icmp eq i64 {flag}, {token}")
        self.branch(mine, caught, "unwind")
        self.unwinds = True
        self.label(caught)
        self.emit("store i64 0, ptr @ctrl_unwinding")
        self.ret(self.value("load i64, ptr @ctrl_value"))

    # Expressions

    def expr(self, node, tail=False):
        """The operand holding the expression's value.

        With `tail`, this may emit the return itself, as a tail call does.
        """
        coerce = getattr(node, "coerce", None)
        result = getattr(self, "expr_" + type(node).__name__)(node, tail and not coerce)
        if coerce:
            self.resume_dead()
            result = self.adapt(result, *coerce, node.line)
        return result

    def number_literal(self, text):
        """The runtime reads the digits; the compiler never makes a double."""
        return self.runtime("ctrl_number_literal", self.program.string(text))

    def expr_Int(self, node, tail):
        return self.number_literal(str(node.value)) if type_name(node.type) == "number" else str(node.value)

    def expr_Num(self, node, tail):
        return self.number_literal(node.text)

    def expr_Str(self, node, tail):
        return self.program.string(node.value)

    def expr_Bool(self, node, tail):
        return "1" if node.value else "0"

    def expr_Var(self, node, tail):
        if node.kind == "local":
            return self.read(node.name)
        info = node.info
        if info.is_function:
            return self.program.function_value(info)
        return self.value(f"call tailcc i64 {symbol(info.id)}()")

    def expr_Call(self, node, tail):
        if node.mode == "resume":
            return self.expr(node.args[0], tail) if node.args else "0"
        if node.mode == "builtin":
            return self.builtin(node)
        effectful = bool(node.effectful.all())
        if node.mode == "direct":
            args = [self.expr(a) for a in node.args]
            evidence = [self.evidence[e] for e in node.passed]
            return self.call(symbol(node.function.info.id), evidence + args, tail, effectful)
        function = self.expr(node.function)
        args = [self.expr(a) for a in node.args]
        evidence = [self.evidence[e] for e in node.passed]
        return self.call_value(function, evidence + args, tail, effectful)

    def expr_Perform(self, node, tail):
        handler = self.evidence[node.effect_info.id]
        args = [self.expr(a) for a in node.args]
        operation = self.load(handler, 1 + node.operation.index)
        if node.operation.kind != "final":
            return self.call_value(operation, args, tail, True)
        result = self.call_value(operation, args, False, True)
        token = self.load(handler)
        self.emit(f"store i64 {token}, ptr @ctrl_unwinding")
        self.emit(f"store i64 {result}, ptr @ctrl_value")
        self.stop("br label %unwind")
        self.unwinds = True
        self.resume_dead()
        return "0"

    def builtin(self, node):
        name = node.builtin
        args = [self.expr(a) for a in node.args]
        direct = {
            "byteAt": "ctrl_string_byte_at", "slice": "ctrl_string_slice", "join": "ctrl_string_join",
            "truncate": "ctrl_truncate",
        }
        if name in direct:
            return self.runtime(direct[name], *args)
        if name == "length":
            kind = "string" if type_name(node.of) == "string" else "list"
            return self.runtime(f"ctrl_{kind}_length", *args)
        if name == "toString":
            return self.runtime(f"ctrl_{type_name(node.of)}_to_string", *args)
        if name == "toNumber":
            converted = self.value(f"sitofp i64 {args[0]} to double")
            return self.value(f"bitcast double {converted} to i64")
        if name == "emptyMap":
            return "0"
        if name == "sum":
            return self.runtime(f"ctrl_list_sum_{type_name(node.of)}", *args)
        if name == "contains":
            return self.runtime("ctrl_list_contains", *args, equality_kind(node.of))
        if name == "set" and type_name(node.of) == "List":
            return self.runtime("ctrl_list_set", *args)
        if name == "keys":
            return self.runtime("ctrl_map_keys", *args)
        kind = equality_kind(t.prune(node.of).args[0])
        return self.runtime(f"ctrl_map_{name}", *args, kind)

    def expr_Construct(self, node, tail):
        case = node.case
        if node.is_function:
            return self.program.case_value(case.index, len(case.fields))
        if not node.args:
            return self.program.nullary(case.index)
        return self.block_of([str(case.index)] + [self.expr(a) for a in node.args])

    def expr_Field(self, node, tail):
        return self.load(self.expr(node.record), node.offset)

    def expr_Index(self, node, tail):
        items = self.expr(node.list)
        return self.runtime("ctrl_list_get", items, self.expr(node.index))

    def expr_Record(self, node, tail):
        base = self.expr(node.spread) if node.spread is not None else None
        given = {name: self.expr(value) for _, name, value in node.items}
        words = [given[n] if n in given else self.load(base, i) for i, n in enumerate(node.layout)]
        return self.block_of(words)

    def expr_ListLit(self, node, tail):
        result = "0"
        for spread, value in node.items:
            operand = self.expr(value)
            result = self.runtime("ctrl_list_concat" if spread else "ctrl_list_append", result, operand)
        return result

    def expr_Lambda(self, node, tail):
        return self.closure(
            "lambda", node.params, node.passed, free_names(node.body, set()), False,
            lambda inner: inner.body(node.body),
        )

    def expr_Unary(self, node, tail):
        if node.op == "literal":
            return self.expr(node.operand)
        operand = self.expr(node.operand)
        if node.op == "!":
            return self.value(f"xor i64 {operand}, 1")
        if type_name(node.type) == "number":
            negated = self.value(f"fneg double {self.double(operand)}")
            return self.value(f"bitcast double {negated} to i64")
        return self.checked("ssub", "0", operand)

    def double(self, operand):
        return self.value(f"bitcast i64 {operand} to double")

    def checked(self, operation, left, right):
        pair = self.value(f"call {{ i64, i1 }} @llvm.{operation}.with.overflow.i64(i64 {left}, i64 {right})")
        result = self.value(f"extractvalue {{ i64, i1 }} {pair}, 0")
        bad = self.value(f"extractvalue {{ i64, i1 }} {pair}, 1")
        self.stop_if(bad, "ctrl_overflow")
        return result

    def stop_if(self, condition, function):
        stop, carry = self.labels("stop", "carry")
        self.branch(condition, stop, carry)
        self.label(stop)
        self.emit(f"call void @{function}()")
        self.stop("unreachable")
        self.label(carry)

    def expr_Binary(self, node, tail):
        op = node.op
        if op in ("&&", "||"):
            slot = self.result_slot()
            left = self.expr(node.left)
            self.emit(f"store i64 {left}, ptr {slot}")
            more, done = self.labels("more", "done")
            condition = self.truth(left)
            self.branch(condition, *((more, done) if op == "&&" else (done, more)))
            self.label(more)
            right = self.expr(node.right)
            self.emit(f"store i64 {right}, ptr {slot}")
            self.jump(done)
            self.label(done)
            return self.value(f"load i64, ptr {slot}")
        left = self.expr(node.left)
        right = self.expr(node.right)
        kind = type_name(node.operand)
        if "." in kind:  # a union without fields: the tags say which case
            left, right = self.load(left), self.load(right)
        if kind == "string":
            if op == "+":
                return self.runtime("ctrl_string_concat", left, right)
            same = self.runtime("ctrl_string_equal", left, right)
            return same if op == "==" else self.value(f"xor i64 {same}, 1")
        if kind == "number":
            a, b = self.double(left), self.double(right)
            if op in NUMBER_COMPARE:
                bit = self.value(f"fcmp {NUMBER_COMPARE[op]} double {a}, {b}")
                return self.value(f"zext i1 {bit} to i64")
            instruction = {"+": "fadd", "-": "fsub", "*": "fmul", "/": "fdiv"}[op]
            result = self.value(f"{instruction} double {a}, {b}")
            return self.value(f"bitcast double {result} to i64")
        if op in INTEGER_COMPARE:
            bit = self.value(f"icmp {INTEGER_COMPARE[op]} i64 {left}, {right}")
            return self.value(f"zext i1 {bit} to i64")
        if op in OVERFLOWING:
            return self.checked(OVERFLOWING[op], left, right)
        self.stop_if(self.value(f"icmp eq i64 {right}, 0"), "ctrl_divide_by_zero")
        minus_one = self.value(f"icmp eq i64 {right}, -1")
        if op == "/":
            smallest = self.value(f"icmp eq i64 {left}, {-2**63}")
            self.stop_if(self.value(f"and i1 {minus_one}, {smallest}"), "ctrl_overflow")
            return self.value(f"sdiv i64 {left}, {right}")
        # x % -1 is 0, and LLVM leaves the smallest integer % -1 undefined.
        divisor = self.value(f"select i1 {minus_one}, i64 1, i64 {right}")
        return self.value(f"srem i64 {left}, {divisor}")

    def expr_Match(self, node, tail):
        return self.match(node, tail)

    def match(self, node, tail):
        subject = self.expr(node.subject)
        slot = None if tail else self.result_slot()
        (done,) = self.labels("matched")
        reached = False
        for arm in node.arms:
            (following,) = self.labels("arm")
            saved = dict(self.names)
            self.resume_dead()
            self.pattern(arm.pattern, subject, following)
            if isinstance(arm.body, s.Block):
                self.block(arm.body, tail)
                operand = "0"
            else:
                operand = self.expr(arm.body, tail)
            if self.open:
                if tail:
                    self.ret(operand)
                else:
                    self.emit(f"store i64 {operand}, ptr {slot}")
                    self.jump(done)
                    reached = True
            self.names = saved
            self.label(following)
        self.stop("unreachable")  # the checker has seen that the arms cover every value
        if not reached:
            return "0"
        self.label(done)
        return self.value(f"load i64, ptr {slot}")

    def require(self, condition, otherwise):
        (carry,) = self.labels("fits")
        self.branch(condition, carry, otherwise)
        self.label(carry)

    def pattern(self, node, operand, otherwise):
        """Jump to `otherwise` unless the value fits, binding the pattern's names."""
        if isinstance(node, s.PWild):
            return
        if isinstance(node, s.PName):
            self.names[node.name] = ("value", operand)
        elif isinstance(node, s.PNil):
            self.require(self.value(f"icmp eq i64 {operand}, 0"), otherwise)
        elif isinstance(node, s.PCons):
            self.require(self.truth(operand), otherwise)
            if not isinstance(node.head, s.PWild):
                self.pattern(node.head, self.runtime("ctrl_list_get", operand, "0"), otherwise)
            if not isinstance(node.tail, s.PWild):
                self.pattern(node.tail, self.runtime("ctrl_list_tail", operand), otherwise)
        else:
            if len(node.case.union.cases) > 1:
                tag = self.load(operand)
                self.require(self.value(f"icmp eq i64 {tag}, {node.case.index}"), otherwise)
            for index, argument in enumerate(node.args):
                if not isinstance(argument, s.PWild):
                    self.pattern(argument, self.load(operand, index + 1), otherwise)


def lower(scopes):
    return Program(scopes).emit()
