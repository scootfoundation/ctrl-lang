"""A recursive descent parser for docs/grammar.md."""
import syntax as s
from errors import CompileError
from lexer import tokenize

COMPARISONS = ("==", "!=", "<", "<=", ">", ">=")
BASIC_TYPES = ("number", "integer", "boolean", "string", "void", "never")


class Parser:
    def __init__(self, path, source):
        self.path = path
        self.tokens = tokenize(path, source)
        self.at = 0

    # Reading tokens

    @property
    def token(self):
        return self.tokens[self.at]

    def peek(self, ahead=1):
        return self.tokens[min(self.at + ahead, len(self.tokens) - 1)]

    def is_(self, text, token=None):
        """Is the token this symbol or reserved word?"""
        token = token or self.token
        if text == "[":
            return token.kind in ("symbol", "index") and token.text == "["
        return token.kind in ("symbol", "word") and token.text == text

    def fail(self, message=None):
        found = self.token.text if self.token.kind != "string" else "a string"
        raise CompileError(self.path, self.token.line, message or f"unexpected {found}")

    def advance(self):
        token = self.token
        self.at += 1
        return token

    def take(self, text):
        if self.is_(text):
            return self.advance()
        return None

    def expect(self, text):
        return self.take(text) or self.fail(f"expected {text} before {self.token.text}")

    def name(self, kind):
        if self.token.kind != kind:
            wanted = "a name" if kind == "lower" else "a capitalised name"
            self.fail(f"expected {wanted} before {self.token.text}")
        return self.advance().text

    def separated(self, item, close):
        """`item {"," item}` followed by `close`."""
        items = [item()]
        while self.take(","):
            items.append(item())
        self.expect(close)
        return items

    def arguments(self):
        self.expect("(")
        if self.take(")"):
            return []
        return self.separated(self.expression, ")")

    def followed_by_arrow(self):
        """Is the `)` matching the current `(` followed by `=>`?"""
        depth = 0
        for index in range(self.at, len(self.tokens)):
            token = self.tokens[index]
            if self.is_("(", token):
                depth += 1
            elif self.is_(")", token):
                depth -= 1
                if depth == 0:
                    return self.is_("=>", self.tokens[index + 1])
        return False

    def opens_record(self):
        following = self.peek()
        return self.is_("...", following) or (following.kind == "lower" and self.is_(":", self.peek(2)))

    # Modules and declarations

    def module(self):
        line = self.token.line
        if self.token.text not in ("pure", "state", "shell"):
            if self.token.text in ("model", "trusted"):
                self.fail(f"{self.token.text} is not supported yet")
            self.fail("a file starts with pure, state or shell")
        role = self.advance().text
        self.expect("module")
        name = self.module_name()
        self.expect("exports")
        exports = self.name_list()
        self.expect(";")
        imports = []
        while self.is_("import"):
            start = self.advance().line
            names = self.name_list()
            self.expect("from")
            self.expect("module")
            imports.append(s.Import(start, names, self.module_name()))
            self.expect(";")
        declarations = []
        while self.token.kind != "end":
            declarations.append(self.declaration())
        return s.Module(line, role, name, exports, imports, declarations)

    def module_name(self):
        parts = [self.name("lower")]
        while self.take("/"):
            parts.append(self.name("lower"))
        return "/".join(parts)

    def name_list(self):
        self.expect("{")

        def one():
            if self.token.kind not in ("lower", "upper"):
                self.fail()
            return (self.token.line, self.advance().text)

        return self.separated(one, "}")

    def declaration(self):
        if self.is_("type"):
            return self.type_declaration()
        if self.is_("effect") or self.is_("external"):
            return self.effect_declaration()
        line = self.token.line
        name = self.name("lower")
        params = self.type_parameters()
        annotation = None
        value_line = line
        if params or self.is_(":"):
            self.expect(":")
            annotation = self.type_()
            value_line = self.token.line
            if self.name("lower") != name:
                raise CompileError(self.path, value_line, f"expected the definition of {name}")
        self.expect("=")
        value = self.expression()
        self.expect(";")
        return s.ValueDecl(line, name, params, annotation, value, value_line)

    def type_parameters(self):
        if not self.take("<"):
            return []
        return self.separated(lambda: self.name("upper"), ">")

    def type_declaration(self):
        line = self.expect("type").line
        name = self.name("upper")
        params = self.type_parameters()
        cases = alias = None
        if self.take("="):
            cases = [self.case()]
            while self.take("|"):
                cases.append(self.case())
        else:
            self.expect(":")
            alias = self.type_()
        if self.token.text == "onRelease":
            self.fail("onRelease is not supported yet")
        self.expect(";")
        return s.TypeDecl(line, name, params, cases, alias)

    def case(self):
        line = self.token.line
        name = self.name("upper")
        fields = []
        if self.take("("):
            fields = self.separated(self.type_, ")")
        return (line, name, fields)

    def effect_declaration(self):
        line = self.token.line
        external = bool(self.take("external"))
        self.expect("effect")
        name = self.name("upper")
        if self.is_("<"):
            self.fail("effect type parameters are not supported yet")
        self.expect("{")
        operations = []
        while not operations or not self.take("}"):
            start = self.token.line
            if not (self.is_("query") or self.is_("mutation") or self.is_("final")):
                self.fail("expected query, mutation or final")
            kind = self.advance().text
            operation = self.name("lower")
            if self.is_("<"):
                self.fail("operation type parameters are not supported yet")
            self.expect(":")
            annotation = self.type_()
            if not isinstance(annotation, s.TypeFunction):
                raise CompileError(self.path, start, "an operation needs a function type")
            self.expect(";")
            operations.append((start, kind, operation, annotation))
        return s.EffectDecl(line, name, operations, external)

    # Types

    def type_(self):
        line = self.token.line
        if self.is_("("):
            if self.followed_by_arrow():
                self.advance()
                params = [] if self.take(")") else self.separated(self.type_, ")")
                return self.function_type(line, params)
            return self.plain_type()
        named = self.plain_type()
        if isinstance(named, s.TypeName) and self.is_("=>"):
            return self.function_type(line, [named])
        return named

    def function_type(self, line, params):
        self.expect("=>")
        result = self.plain_type()
        uses = []
        if self.take("uses"):
            if self.take("{"):
                uses = self.separated(lambda: (self.token.line, self.name("upper")), "}")
            else:
                uses = [(self.token.line, self.name("upper"))]
        return s.TypeFunction(line, params, result, uses)

    def plain_type(self):
        line = self.token.line
        if self.take("("):
            inner = self.type_()
            if not isinstance(inner, s.TypeFunction):
                self.fail("brackets here go round a function type")
            self.expect(")")
            return inner
        if self.take("{"):
            def field():
                name = self.name("lower")
                self.expect(":")
                return (name, self.type_())

            return s.TypeRecord(line, self.separated(field, "}"))
        if self.token.kind == "lower" and self.token.text in BASIC_TYPES:
            return s.TypeName(line, self.advance().text, [])
        if self.token.kind == "integer":
            self.fail("bounded integers are not supported yet")
        name = self.name("upper")
        args = []
        if self.take("<"):
            args = self.separated(self.type_, ">")
        return s.TypeName(line, name, args)

    # Statements

    def body(self):
        """A function body, where a `try` may come last."""
        line = self.expect("{").line
        statements = []
        while not self.take("}"):
            if self.is_("try"):
                statements.append(self.try_())
                self.expect("}")
                break
            statements.append(self.statement())
        return s.Block(line, statements)

    def block(self):
        line = self.expect("{").line
        statements = []
        while not self.take("}"):
            statements.append(self.statement())
        return s.Block(line, statements)

    def statement(self):
        line = self.token.line
        if self.is_("return"):
            self.advance()
            value = None if self.is_(";") else self.expression()
            self.expect(";")
            return s.Return(line, value)
        if self.is_("if"):
            return self.if_()
        mutable = bool(self.take("mutable"))
        if mutable or (self.token.kind == "lower" and self.is_("=", self.peek())):
            name = self.name("lower")
            self.expect("=")
            value = self.expression()
            self.expect(";")
            return s.Let(line, name, value, mutable)
        value = self.expression()
        self.expect(";")
        return s.ExprStmt(line, value)

    def if_(self):
        line = self.expect("if").line
        self.expect("(")
        condition = self.expression()
        self.expect(")")
        then = self.block()
        otherwise = None
        if self.take("else"):
            otherwise = self.if_() if self.is_("if") else self.block()
        return s.If(line, condition, then, otherwise)

    def try_(self):
        line = self.expect("try").line
        block = self.block()
        handle_line = self.expect("handle").line
        self.expect("{")
        clauses = []
        while not clauses or not self.take("}"):
            start = self.expect("on").line
            effect = self.name("upper")
            self.expect(".")
            operation = self.name("lower")
            self.expect("do")
            if not (self.is_("(") and self.followed_by_arrow()):
                self.fail("a clause is written (arguments) => result")
            function = self.lambda_()
            self.expect(";")
            clauses.append(s.Clause(start, effect, operation, function))
        return s.Try(line, block, clauses, handle_line)

    # Expressions

    def expression(self):
        if self.is_("(") and self.followed_by_arrow():
            return self.lambda_()
        if self.is_("match"):
            return self.match_()
        return self.pipe()

    def lambda_(self):
        line = self.expect("(").line
        params = [] if self.take(")") else self.separated(lambda: self.name("lower"), ")")
        self.expect("=>")
        if self.is_("{") and not self.opens_record():
            return s.Lambda(line, params, self.body())
        return s.Lambda(line, params, self.expression())

    def match_(self):
        line = self.expect("match").line
        subject = self.pipe()
        self.expect("{")
        arms = []
        while not arms or not self.take("}"):
            start = self.token.line
            pattern = self.arm_pattern()
            self.expect("then")
            if self.is_("{") and not self.opens_record():
                body = self.block()
            else:
                body = self.expression()
            arms.append(s.Arm(start, pattern, body))
        return s.Match(line, subject, arms)

    def arm_pattern(self):
        if not (self.token.kind == "upper" or self.is_("[")):
            self.fail("an arm starts with a case or a list pattern")
        return self.pattern()

    def pattern(self):
        line = self.token.line
        if self.take("_"):
            return s.PWild(line)
        if self.token.kind == "lower":
            return s.PName(line, self.advance().text)
        if self.take("["):
            if self.take("]"):
                return s.PNil(line)
            head = self.pattern()
            self.expect(",")
            self.expect("...")
            if self.take("_"):
                tail = s.PWild(line)
            else:
                tail = s.PName(line, self.name("lower"))
            self.expect("]")
            return s.PCons(line, head, tail)
        name = self.name("upper")
        args = []
        if self.take("("):
            args = self.separated(self.pattern, ")")
        return s.PCase(line, name, args)

    def pipe(self):
        value = self.binary(0)
        while self.take("|>"):
            value = self.pipe_target(value)
        return value

    def pipe_target(self, value):
        line = self.token.line
        if self.token.kind == "upper":
            name = self.advance().text
            if not self.take("."):
                args = self.arguments() if self.is_("(") else []
                return s.Construct(line, name, [value] + args)
            operation = self.name("lower")
            args = self.arguments() if self.is_("(") else []
            return s.Perform(line, name, operation, [value] + args)
        target = s.Var(line, self.name("lower"))
        while self.take("."):
            target = s.Field(line, target, self.name("lower"))
        args = self.arguments() if self.is_("(") else []
        return s.Call(line, target, [value] + args)

    LEVELS = (("||",), ("&&",), COMPARISONS, ("+", "-"), ("*", "/", "%"))

    def binary(self, level):
        if level == len(self.LEVELS):
            return self.unary()
        operators = self.LEVELS[level]
        left = self.binary(level + 1)
        while self.token.kind == "symbol" and self.token.text in operators:
            operator = self.advance()
            right = self.binary(level + 1)
            left = s.Binary(operator.line, operator.text, left, right)
            if operators == COMPARISONS:
                if self.token.kind == "symbol" and self.token.text in operators:
                    self.fail("comparisons do not chain")
        return left

    def unary(self):
        line = self.token.line
        if self.is_("!") or self.is_("-"):
            operator = self.advance().text
            return s.Unary(line, operator, self.unary())
        if self.token.kind == "upper":
            name = self.advance().text
            if self.is_("."):
                self.advance()
                operation = self.name("lower")
                value = s.Perform(line, name, operation, self.arguments())
                return self.postfix(value)
            return s.Construct(line, name, self.arguments() if self.is_("(") else None)
        return self.postfix(self.primary())

    def postfix(self, value):
        while True:
            line = self.token.line
            if self.take("."):
                value = s.Field(line, value, self.name("lower"))
            elif self.is_("("):
                value = s.Call(line, value, self.arguments())
            elif self.token.kind == "index":
                self.advance()
                index = self.expression()
                self.expect("]")
                value = s.Index(line, value, index)
            else:
                return value

    def primary(self):
        token = self.token
        line = token.line
        if token.kind == "integer":
            self.advance()
            return s.Int(line, int(token.text))
        if token.kind == "number":
            self.advance()
            number = s.Num(line, float(token.text))
            number.text = token.text
            return number
        if token.kind == "string":
            self.advance()
            return s.Str(line, token.text)
        if token.kind == "lower":
            self.advance()
            if token.text == "decode" and self.is_("<") and self.peek().text in BASIC_TYPES:
                self.fail("decode is not supported yet")
            return s.Var(line, token.text)
        if self.take("true"):
            return s.Bool(line, True)
        if self.take("false"):
            return s.Bool(line, False)
        if self.take("resume"):
            return s.Resume(line)
        if self.take("("):
            value = self.expression()
            self.expect(")")
            return value
        if self.take("["):
            return self.list_(line)
        if self.take("{"):
            return self.record(line)
        self.fail()

    def list_(self, line):
        def item():
            spread = bool(self.take("..."))
            return (spread, self.expression())

        return s.ListLit(line, [] if self.take("]") else self.separated(item, "]"))

    def record(self, line):
        spread = None
        if self.take("..."):
            spread = self.expression()
            self.expect(",")

        def field():
            start = self.token.line
            name = self.name("lower")
            self.expect(":")
            return (start, name, self.expression())

        return s.Record(line, spread, self.separated(field, "}"))


def parse(path, source):
    return Parser(path, source).module()
