"""Random Trellis programs, each run both compiled and as the Lean translation.

    python3 tools/fuzz_translation.py FIRST COUNT [--jobs N] [--out FILE] [--mutate NAME]

Each program exports `report: () => List<string>`, as tools/check_translation.py
expects. The compiled program and its Lean translation must print the same lines,
or both must stop for the same reason. Results go to a JSON-lines file, one line
per program, with the constructs in its generated text. The skeleton every program
has (the handler functions, the effect uses and the describe template) puts some
constructs in all of them, so only the others tell programs apart. FUZZ_STOPS=1 makes programs
that stop more often: indexing out of range, overflow and division by zero.

--mutate NAME breaks the translation on purpose, to check that a difference is
caught. See MUTANTS. Needs Lean at the version in verify/lean/lean-toolchain
(docs/guide/proofs.md).
"""

import json
import os
import random
import re
import shutil
import subprocess
import sys
import time
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean as L  # noqa: E402

STOPS = os.environ.get("FUZZ_STOPS") == "1"

# ---- the programs


INT, BOOL, STR, LINT, LSTR, OPT, SHAPE, PT = "int", "bool", "str", "lint", "lstr", "opt", "shape", "pt"
TEXT = {INT: "integer", BOOL: "boolean", STR: "string", LINT: "List<integer>", LSTR: "List<string>",
        OPT: "Option<integer>", SHAPE: "Shape", PT: "Point"}
ELEM = {LINT: INT, LSTR: STR}
SHOW = {INT: "toString", BOOL: "showBool", STR: "showStr", LINT: "showList", LSTR: "showListS",
        OPT: "showOpt", SHAPE: "showShape", PT: "showPt"}
PARAM_TYPES = [INT, BOOL, STR, LINT, LSTR, OPT, SHAPE, PT]
RET_TYPES = [INT, BOOL, STR, LINT, OPT, SHAPE, PT, LSTR]

PRELUDE_TYPES = """type Shape = Circle(integer) | Square(integer, integer) | Dot;
type Point: { x: integer, y: integer };
"""

PRELUDE_EFFECTS = """effect Counter { query current: () => integer; mutation add: (integer) => void; }
effect Log { mutation log: (string) => void; }
effect Fail { final fail: (integer) => never; }
"""

PRELUDE_FUNCS = """
showBool: (boolean) => string
showBool = (b) => if (b) then "yes" else "no";

showStr: (string) => string
showStr = (s) => s;

showList: (List<integer>) => string
showList = (xs) => join(map(xs, (n) => toString(n)), ",");

showListS: (List<string>) => string
showListS = (xs) => join(xs, ";");

showOpt: (Option<integer>) => string
showOpt = (o) => match o {
  Some(n) then toString(n)
  None then "none"
};

showShape: (Shape) => string
showShape = (s) => match s {
  Circle(r) then "c" + toString(r)
  Square(w, h) then "s" + toString(w * h)
  Dot then "d"
};

showPt: (Point) => string
showPt = (p) => "(" + toString(p.x) + "," + toString(p.y) + ")";

total: (List<integer>) => integer
total = (list) => match list {
  []              then 0
  [head, ...tail] then head + total(tail)
};

firstOr<T>: (List<T>, T) => T
firstOr = (list, fallback) => match list {
  []              then fallback
  [head, ...tail] then head
};

pick<T>: (boolean, T, T) => T
pick = (flag, a, b) => if (flag) then a else b;
"""

LITERAL_STRINGS = ['"a"', '"bc"', '"x y"', '""', '"q1"', '"-"']


class Fn:
    def __init__(self, name, params, ret, layer, uses=()):
        self.name, self.params, self.ret, self.layer, self.uses = name, params, ret, layer, uses


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.features = set()
        self.fns = []      # callable Fn objects in definition order
        self.counter = 0

    def fresh(self, prefix):
        self.counter += 1
        return f"{prefix}{self.counter}"

    # ---- expressions
    def lit(self, t):
        r = self.r
        if t == INT:
            return str(r.randint(0, 9))
        if t == BOOL:
            return r.choice(["true", "false"])
        if t == STR:
            return r.choice(LITERAL_STRINGS)
        if t in (LINT, LSTR):
            n = r.randint(0, 3)
            return "[" + ", ".join(self.lit(ELEM[t]) for _ in range(n)) + "]"
        if t == OPT:
            return r.choice(["None", f"Some({self.lit(INT)})"])
        if t == SHAPE:
            return r.choice(["Dot", f"Circle({self.lit(INT)})", f"Square({self.lit(INT)}, {self.lit(INT)})"])
        if t == PT:
            return f"{{ x: {self.lit(INT)}, y: {self.lit(INT)} }}"
        raise ValueError(t)

    def vars_of(self, env, t):
        return [name for name, vt, _ in env if vt == t]

    def callables(self, t, ctx):
        out = []
        for fn in self.fns:
            if fn.ret != t:
                continue
            if fn.layer == "P":
                out.append(fn)
            elif fn.layer == "E" and ctx.get("effects"):
                out.append(fn)
            elif fn.layer == "H" and ctx.get("pure_call", True):
                out.append(fn)
        return out

    def args(self, params, env, ctx, depth):
        return ", ".join(self.expr(t, env, ctx, depth - 1) for _, t in params)

    def leaf(self, t, env):
        r = self.r
        names = self.vars_of(env, t)
        if names and r.random() < 0.6:
            return r.choice(names)
        return self.lit(t)

    def expr(self, t, env, ctx, depth=2):
        r = self.r
        if depth <= 0 or r.random() < 0.25:
            return self.leaf(t, env)
        opts = self.options(t, env, ctx, depth)
        if not opts:
            return self.leaf(t, env)
        return r.choice(opts)()

    def options(self, t, env, ctx, depth):
        r = self.r
        E = lambda tt, d=depth - 1: self.expr(tt, env, ctx, d)
        ints = self.vars_of(env, INT)
        opts = []
        if t == INT:
            opts += [lambda: f"({E(INT)} + {E(INT)})", lambda: f"({E(INT)} - {E(INT)})",
                     lambda: f"({E(INT)} * {r.randint(0, 3)})", lambda: f"({E(INT)} % {r.randint(2, 7)})",
                     lambda: f"({E(INT)} / {r.randint(1, 5)})", lambda: f"-{E(INT)}",
                     lambda: f"(if ({E(BOOL)}) then {E(INT)} else {E(INT)})",
                     lambda: f"{E(PT)}.x", lambda: f"{E(PT)}.y",
                     lambda: f"length({E(LINT)})", lambda: f"total({E(LINT)})",
                     lambda: f"firstOr({E(LINT)}, {E(INT)})",
                     lambda: f"pick({E(BOOL)}, {E(INT)}, {E(INT)})",
                     lambda: (lambda k: f"(match {E(OPT)} {{ Some({k}) then {k} + {E(INT)}  None then {E(INT)} }})")(self.fresh("m")),
                     lambda: f"fold({E(LINT)}, {E(INT)}, {self.lam(env, ctx, depth, [INT, INT], INT)})"]
            if rnd_chance(r, 0.08):
                opts.append(lambda: f"({E(INT)} / {E(INT)})")   # may stop on a zero divisor
                self.features.add("division by a variable")
            if STOPS:
                opts.append(lambda: f"{E(LINT)}[{E(INT)} % 4]")
                opts.append(lambda: f"({E(INT)} * 4611686018427387904)")
                opts.append(lambda: f"({E(INT)} / length({E(LINT)}))")
                opts.append(lambda: f"({E(INT)} % ({E(INT)} - {E(INT)}))")
            if ctx.get("effects"):
                opts.append(lambda: "Counter.current()")
            opts += [self.call_opt(INT, env, ctx, depth)] * 2
        elif t == BOOL:
            opts += [lambda: f"({E(INT)} < {E(INT)})", lambda: f"({E(INT)} == {E(INT)})",
                     lambda: f"({E(BOOL)} && {E(BOOL)})", lambda: f"({E(BOOL)} || {E(BOOL)})",
                     lambda: f"!{E(BOOL)}", lambda: f"({E(INT)} >= {E(INT)})",
                     lambda: f"contains({E(LINT)}, {E(INT)})",
                     lambda: f"all({E(LINT)}, {self.lam(env, ctx, depth, [INT], BOOL)})",
                     lambda: f"({E(STR)} != {E(STR)})", lambda: f"({E(BOOL)} == {E(BOOL)})"]
            opts += [self.call_opt(BOOL, env, ctx, depth)]
        elif t == STR:
            opts += [lambda: f"({E(STR)} + {E(STR)})", lambda: f"toString({E(INT)})",
                     lambda: f"`${{{E(STR)}}}-${{toString({E(INT)})}}`",
                     lambda: f"join({E(LSTR)}, \",\")", lambda: f"replace({E(STR)}, \"a\", \"b\")",
                     lambda: f"showShape({E(SHAPE)})", lambda: f"showPt({E(PT)})",
                     lambda: f"showOpt({E(OPT)})", lambda: f"showList({E(LINT)})",
                     lambda: f"(if ({E(BOOL)}) then {E(STR)} else {E(STR)})",
                     lambda: f"firstOr({E(LSTR)}, {E(STR)})",
                     lambda: (lambda h, rest: f"(match {E(LSTR)} {{ [] then \"none\"  [{h}, ...{rest}] then {h} + {E(STR)} }})")(self.fresh("h"), self.fresh("t"))]
            opts += [self.call_opt(STR, env, ctx, depth)]
        elif t == LINT:
            opts += [lambda: f"[...{E(LINT)}, ...{E(LINT)}]", lambda: f"[{E(INT)}, ...{E(LINT)}]",
                     lambda: f"map({E(LINT)}, {self.lam(env, ctx, depth, [INT], INT)})",
                     lambda: f"filter({E(LINT)}, {self.lam(env, ctx, depth, [INT], BOOL)})",
                     lambda: f"[{E(INT)}, {E(INT)}]"]
            opts += [self.call_opt(LINT, env, ctx, depth)]
        elif t == LSTR:
            opts += [lambda: f"split({E(STR)}, \",\")", lambda: f"[{E(STR)}, ...{E(LSTR)}]",
                     lambda: f"map({E(LINT)}, {self.lam(env, ctx, depth, [INT], STR)})"]
            opts += [self.call_opt(LSTR, env, ctx, depth)]
        elif t == OPT:
            opts += [lambda: f"Some({E(INT)})", lambda: "None",
                     lambda: f"(if ({E(BOOL)}) then Some({E(INT)}) else None)"]
            opts += [self.call_opt(OPT, env, ctx, depth)]
        elif t == SHAPE:
            opts += [lambda: f"Circle({E(INT)})", lambda: f"Square({E(INT)}, {E(INT)})", lambda: "Dot",
                     lambda: f"(if ({E(BOOL)}) then Circle({E(INT)}) else Dot)"]
            opts += [self.call_opt(SHAPE, env, ctx, depth)]
        elif t == PT:
            opts += [lambda: f"{{ ...{E(PT)}, x: {E(INT)} }}", lambda: f"{{ x: {E(INT)}, y: {E(INT)} }}"]
            opts += [self.call_opt(PT, env, ctx, depth)]
        return [o for o in opts if o is not None]


    def lam(self, env, ctx, depth, params, body_type):
        """`(p) => e` or `(acc, p) => e`, with fresh names and no mutables in the body."""
        names = [self.fresh("l") for _ in params]
        inner = [(nm, t, False) for nm, t, m in env if not m] + [(nm, t, False) for nm, t in zip(names, params)]
        return "(" + ", ".join(names) + ") => " + self.expr(body_type, inner, ctx, depth - 1)

    def call_opt(self, t, env, ctx, depth):
        fns = self.callables(t, ctx)
        if not fns:
            return None
        fn = self.r.choice(fns)
        def call():
            self.features.add(f"call of {fn.layer} function")
            return f"{fn.name}({self.args(fn.params, env, ctx, depth)})"
        return call

    # ---- statements and bodies
    def block(self, ret, env, ctx, n, depth, allow_return=True):
        """Statements (as lines) that may mutate env's mutables and return early."""
        r = self.r
        lines = []
        for _ in range(n):
            kind = r.random()
            mutables = [(nm, t) for nm, t, m in env if m]
            if kind < 0.25:
                t = r.choice([INT, BOOL, STR, LINT, OPT, SHAPE, PT])
                name = self.fresh("q")
                lines.append(f"mutable {name} = {self.expr(t, env, ctx, depth)};")
                env.append((name, t, True))
                self.features.add("mutable local")
            elif kind < 0.4 and mutables:
                name, t = r.choice(mutables)
                lines.append(f"{name} = {self.expr(t, env, ctx, depth)};")
                self.features.add("assignment")
            elif kind < 0.5:
                name = self.fresh("q")
                t = r.choice([INT, STR, BOOL, LINT])
                lines.append(f"{name} = {self.expr(t, env, ctx, depth)};")
                env.append((name, t, False))
            elif kind < 0.62 and allow_return:
                lines.append(f"if ({self.expr(BOOL, env, ctx, depth)}) {{ return {self.expr(ret, env, ctx, depth)}; }}")
                self.features.add("early return")
            elif kind < 0.72 and mutables:
                name, t = r.choice(mutables)
                lines.append(f"if ({self.expr(BOOL, env, ctx, depth)}) {{ {name} = {self.expr(t, env, ctx, depth)}; }} "
                             f"else {{ {name} = {self.expr(t, env, ctx, depth)}; }}")
                self.features.add("if statement assigning")
            elif kind < 0.8 and ctx.get("effects"):
                op = r.choice(["add", "log", "fail"])
                if op == "add":
                    lines.append(f"Counter.add({self.expr(INT, env, ctx, depth)});")
                    self.features.add("Counter.add")
                elif op == "log":
                    lines.append(f"Log.log({self.expr(STR, env, ctx, depth)});")
                    self.features.add("Log.log")
                else:
                    lines.append(f"if ({self.expr(BOOL, env, ctx, depth)}) {{ Fail.fail({self.expr(INT, env, ctx, depth)}); }}")
                    self.features.add("Fail.fail under a condition")
        return lines

    def plain_function(self, fn, params, layer):
        """A function with a body of statements and a final return."""
        ctx = {"effects": layer == "E", "pure_call": True}
        env = [(p, t, False) for p, t in params]
        lines = self.block(fn.ret, env, ctx, self.r.randint(0, 3), 2)
        lines.append(f"return {self.expr(fn.ret, env, ctx, 2)};")
        return lines

    def handler_function(self, fn, params, effect_calls):
        ctx = {"effects": True, "pure_call": True}
        env = [(p, t, False) for p, t in params]
        pre = [f"mutable so = 0;", f"mutable lines = [];"]
        env_all = env + [("so", INT, True), ("lines", LSTR, True)]
        body = self.block(fn.ret, env_all, ctx, self.r.randint(0, 2), 2)
        for callee in effect_calls:
            args = self.args(callee.params, env_all, ctx, 2)
            body.append(f"lines = [...lines, {SHOW[callee.ret]}({callee.name}({args}))];")
            self.features.add("handled call of an effectful function")
        body.append(f"return {self.expr(fn.ret, env_all, ctx, 2)};")
        clauses = [
            "on Counter.current do () => resume(so);",
            "on Counter.add do (n) => {\n      so = so + n;\n      return resume();\n    };",
            "on Log.log do (text) => {\n      lines = [...lines, text];\n      return resume();\n    };",
            f"on Fail.fail do (code) => {self.expr(fn.ret, env + [('code', INT, False)], {'effects': False}, 1)};",
        ]
        self.features.add("try/handle with Counter, Log and final Fail")
        text = "\n    ".join(body)
        return pre + [f"try {{\n    {text}\n  }} handle {{\n    " + "\n    ".join(clauses) + "\n  }"]

    def recursive_function(self, fn, params):
        n = fn.params  # first param is integer n, the rest are the arguments
        env = [(p, t, False) for p, t in params[1:]]
        base = self.expr(fn.ret, env + [("n", INT, False)], {"effects": False}, 1)
        step = self.expr(fn.ret, env + [("n", INT, False)], {"effects": False}, 1)
        self_call = f"{fn.name}(n - 1, {', '.join(p for p, _ in params[1:])})" if len(params) > 1 else f"{fn.name}(n - 1)"
        if fn.ret == INT:
            tail = f"{step} + {self_call}"
        elif fn.ret == STR:
            tail = f"{step} + {self_call}"
        elif fn.ret == LINT:
            step = self.expr(INT, env + [("n", INT, False)], {"effects": False}, 1)
            tail = f"[{step}, ...{self_call}]"
        else:
            tail = f"{step}"
        self.features.add("recursion")
        return [f"if (n <= 0) {{ return {base}; }}", f"return {tail};"]

    def build(self):
        r = self.r
        out = []   # text blocks of cases.trl after the prelude
        # Pure functions
        n_pure = r.randint(3, 5)
        for _ in range(n_pure):
            ret = r.choice(RET_TYPES)
            params = [(self.fresh("a"), r.choice(PARAM_TYPES)) for _ in range(r.randint(1, 3))]
            fn = Fn(self.fresh("p"), params, ret, "P")
            body = self.plain_function(fn, params, "P")
            self.fns.append(fn)
            sig = f"{fn.name}: ({', '.join(TEXT[t] for _, t in params)}) => {TEXT[ret]}"
            head = f"{fn.name} = ({', '.join(p for p, _ in params)}) => {{"
            out.append(sig + "\n" + head + "\n  " + "\n  ".join(body) + "\n};")
        arms = []
        for case, binds in [("Circle", ["c"]), ("Square", ["w", "h"]), ("Dot", [])]:
            env = [(b, INT, False) for b in binds]
            arms.append(f"  {case}{'(' + ', '.join(binds) + ')' if binds else ''} then {self.expr(INT, env, {'effects': False}, 2)}")
        self.fns.append(Fn("describe", [("s", SHAPE)], INT, "P"))
        out.append("describe: (Shape) => integer\ndescribe = (s) => match s {\n" + "\n".join(arms) + "\n};")
        # Recursive functions over integers with a stop on n <= 0
        for _ in range(r.randint(1, 2)):
            ret = r.choice([INT, STR, LINT])
            params = [("n", INT)] + [(self.fresh("a"), r.choice([INT, STR, LINT])) for _ in range(r.randint(0, 1))]
            fn = Fn(self.fresh("r"), params, ret, "R")
            fn.params = params
            body = self.recursive_function(fn, params)
            self.fns.append(fn)
            sig = f"{fn.name}: ({', '.join(TEXT[t] for _, t in params)}) => {TEXT[ret]}"
            head = f"{fn.name} = ({', '.join(p for p, _ in params)}) => {{"
            out.append(sig + "\n" + head + "\n  " + "\n  ".join(body) + "\n};")
        # Effectful functions (use all three effects)
        effect_fns = []
        for _ in range(r.randint(2, 3)):
            ret = r.choice([INT, STR, BOOL, LINT])
            params = [(self.fresh("a"), r.choice([INT, STR, LINT])) for _ in range(r.randint(1, 2))]
            fn = Fn(self.fresh("e"), params, ret, "E", uses=("Counter", "Log", "Fail"))
            body = self.plain_function(fn, params, "E")
            self.fns.append(fn)
            effect_fns.append(fn)
            sig = f"{fn.name}: ({', '.join(TEXT[t] for _, t in params)}) => {TEXT[ret]} uses {{Counter, Log, Fail}}"
            head = f"{fn.name} = ({', '.join(p for p, _ in params)}) => {{"
            out.append(sig + "\n" + head + "\n  " + "\n  ".join(body) + "\n};")
            self.features.add("function using Counter, Log and Fail")
        # Handlers: pure functions that handle the effects of effectful functions
        handlers = []
        for i in range(r.randint(2, 3)):
            ret = r.choice([INT, STR, BOOL, LINT])
            params = [(self.fresh("a"), r.choice([INT, STR, LINT])) for _ in range(r.randint(0, 2))]
            fn = Fn(self.fresh("h"), params, ret, "H")
            callees = [effect_fns[i % len(effect_fns)]]
            body = self.handler_function(fn, params, callees)
            self.fns.append(fn)
            handlers.append(fn)
            sig = f"{fn.name}: ({', '.join(TEXT[t] for _, t in params)}) => {TEXT[ret]}"
            head = f"{fn.name} = ({', '.join(p for p, _ in params)}) => {{"
            out.append(sig + "\n" + head + "\n  " + "\n  ".join(body) + "\n};")
        # Shape function with match
        self.features.add("match on a union")
        # The report
        exprs = []
        for fn in self.fns:
            if fn.layer == "E":
                continue
            if fn.layer == "H":
                args = ", ".join(self.expr(t, [], {"effects": False}, 1) for _, t in fn.params)
                exprs.append(f"{SHOW[fn.ret]}({fn.name}({args}))")
            elif fn.layer == "R":
                args = ", ".join([str(r.randint(0, 4))] + [self.lit(t) for _, t in fn.params[1:]])
                exprs.append(f"{SHOW[fn.ret]}({fn.name}({args}))")
            else:
                args = ", ".join(self.lit(t) for _, t in fn.params)
                exprs.append(f"{SHOW[fn.ret]}({fn.name}({args}))")
        for _ in range(r.randint(3, 6)):
            t = r.choice(RET_TYPES)
            exprs.append(f"{SHOW[t]}({self.expr(t, [], {'effects': False}, 3)})")
        exprs.append(f"showShape(Circle(total([{', '.join(str(r.randint(0,9)) for _ in range(3))}])))")
        exprs.append(f"toString(firstOr([{r.randint(0, 9)}], {r.randint(0, 9)}) + firstOr([], {r.randint(0, 9)}))")
        report = "report: () => List<string>\nreport = () => [\n  " + ",\n  ".join(exprs) + "\n];"
        self.generated = "\n\n".join(out) + "\n\n" + report
        cases = ("pure module cases exports report;\n\n"
                 "import toString from pure module standard/number;\n"
                 "import map, filter, fold, all, length, contains from pure module standard/list;\n"
                 "import join, split, replace from pure module standard/string;\n\n"
                 + PRELUDE_TYPES + "\n" + PRELUDE_EFFECTS + PRELUDE_FUNCS + "\n"
                 + "\n\n".join(out) + "\n\n" + report + "\n")
        return cases


def rnd_chance(r, p):
    return r.random() < p


MAIN = """shell module main exports main;

import Process from shell module standard/system;
import report from pure module cases;
import join from pure module standard/string;

main: () => void uses Process
main = () => Process.print(join(report(), "\\n") + "\\n");
"""


def program(seed):
    g = Gen(seed)
    text = g.build()
    return text, MAIN, g.features | scan(g.generated)


# Constructs the programs use, found in the text. Used to say what is covered.
SCAN = [
    ("Option: Some, None", r"\bSome\("), ("match on an Option", r"match [^{]*\{\s*Some"),
    ("match on a list", r"\[head|\[h[0-9]*, \.\.\.|\[\] then"),
    ("match on a union", r"match s \{|match [a-z0-9]+ \{\s*Circle"),
    ("union constructors", r"\bCircle\(|\bSquare\(|\bDot\b"), ("record literal", r"\{ x: "),
    ("record update", r"\{ \.\.\."), ("field access", r"\}\.[xy]\b|\bp\.[xy]\b"),
    ("string template", r"`"), ("toString", r"toString\("), ("join, split, replace", r"\b(join|split|replace)\("),
    ("map", r"\bmap\("), ("filter", r"\bfilter\("), ("fold", r"\bfold\("), ("all", r"\ball\("),
    ("contains", r"\bcontains\("), ("length", r"\blength\("), ("list spread", r"\[\.\.\."),
    ("lambda as argument", r"\(\w+(, \w+)?\) => "), ("if-then-else expression", r"\(if \("),
    ("if statement", r"^\s*if \(", ), ("early return", r"\{ return "), ("mutable local", r"\bmutable "),
    ("assignment", r"^\s*q\d+ = |^\s*so = |^\s*lines = "),
    ("% and /", r" % | / "), ("unary minus", r"-\("), ("&&, ||, !", r"&&|\|\||!\("),
    ("comparison", r" (<|<=|>|>=|==|!=) "), ("generic function", r"\b(firstOr|pick)\("),
    ("recursion", r"\bn - 1\b"), ("Counter.current", r"Counter\.current\(\)"),
    ("Counter.add", r"Counter\.add\("), ("Log.log", r"Log\.log\("), ("Fail.fail", r"Fail\.fail\("),
    ("try/handle", r"\btry \{"), ("resume with a value", r"resume\(so\)"), ("Lean-style `is` check", r"\bis [A-Z]"),
]


def scan(text):
    import re
    found = set()
    for name, pattern in SCAN:
        if re.search(pattern, text, re.M):
            found.add(name)
    return found

# ---- running them



RUN = L.ROOT / "build" / "fuzz"
PRELUDE = L.ROOT / "build" / "fuzz-prelude"
LEAN = None
RUNNER = """import Model
def stopName : Trellis.Stop → String
  | .overflow => "overflow"
  | .divisionByZero => "divisionByZero"
  | .badIndex => "badIndex"
def main : IO Unit :=
  match («cases».«report» ()).run with
  | some (.ok lines) => for line in lines do IO.println (String.fromUTF8! (ByteArray.mk line.toArray))
  | some (.error why) => IO.println s!"stopped: {stopName why}"
  | _ => IO.println "stopped: other"
#eval main
"""

# the compiled runtime's stop message, as the reason the RUNNER prints
REASONS = [("integer overflow", "overflow"), ("division by zero", "divisionByZero"),
           ("index out of range", "badIndex")]


def compiled_reason(stderr):
    for message, reason in REASONS:
        if message in stderr:
            return f"stopped: {reason}\n"
    return "stopped: " + stderr.strip()[:200] + "\n"


def env_for(build):
    return {**os.environ, "PATH": f"{Path(LEAN).parent}:{os.environ['PATH']}",
            "LEAN_PATH": f"{PRELUDE}:{build}"}


def lean_file(name, build):
    return subprocess.run([LEAN, f"{name}.lean", "-o", f"{name}.olean"], cwd=build,
                          env=env_for(build), capture_output=True, text=True)


MUTANT = "none"


def one(args):
    seed, mutate = args
    case = RUN / f"s{seed}"
    build = case / "build"
    if case.exists():
        shutil.rmtree(case)
    case.mkdir(parents=True)
    text, main_text, features = program(seed)
    (case / "cases.trl").write_text(text)
    (case / "main.trl").write_text(main_text)
    build.mkdir()
    res = {"seed": seed, "features": sorted(features)}
    built = subprocess.run([L.ROOT / "trellis", case, build / "program"], capture_output=True, text=True)
    if built.returncode:
        res["result"] = "generator-rejected"
        res["detail"] = (built.stdout + built.stderr).strip()[:400]
        return res
    problem = L.translate(case, build / "Model.lean", ["=cases.report"])
    if problem:
        res["result"] = "translator-refused"
        res["detail"] = problem[:400]
        return res
    if mutate:
        model = build / "Model.lean"
        model.write_text(break_translation(model.read_text()))
    try:
        ran = subprocess.run([build / "program"], capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        res["result"] = "compiled-timeout"
        return res
    if ran.returncode not in (0, 2):
        res["result"] = "compiled-crashed"
        res["detail"] = ran.stderr[:400]
        return res
    compiled = compiled_reason(ran.stderr) if ran.returncode == 2 else ran.stdout
    model = lean_file("Model", build)
    if model.returncode:
        res["result"] = "lean-rejects"
        res["detail"] = (model.stdout + model.stderr)[:600]
        return res
    (build / "Run.lean").write_text(RUNNER)
    evaluated = lean_file("Run", build)
    if evaluated.returncode:
        res["result"] = "lean-run-failed"
        res["detail"] = (evaluated.stdout + evaluated.stderr)[:600]
        return res
    res["stopped"] = ran.returncode == 2
    res["reason"] = compiled.strip() if res["stopped"] else None
    if evaluated.stdout != compiled:
        res["result"] = "MISMATCH"
        res["detail"] = f"compiled {compiled[:500]!r}\nlean {evaluated.stdout[:500]!r}"
        return res
    res["result"] = "agree"
    return res


MUTANTS = {
    "none": lambda text: text,
    "add-as-sub": lambda text: text.replace("Trellis.add ", "Trellis.sub "),
    "mul-as-add": lambda text: text.replace("Trellis.mul ", "Trellis.add "),
    "le-as-lt": lambda text: text.replace(" ≤ ", " < "),
    "reason-div-as-overflow": lambda text: text,   # applied to the prelude, see main
}


def break_translation(text):
    return MUTANTS[MUTANT](text)


# every program is meant to compile and translate, so one that does not is a failure too
FAILURES = ("MISMATCH", "lean-rejects", "lean-run-failed", "compiled-crashed", "compiled-timeout",
            "generator-rejected", "translator-refused")


def main():
    global LEAN
    first, count = int(sys.argv[1]), int(sys.argv[2])
    jobs = 4
    global MUTANT
    MUTANT = sys.argv[sys.argv.index("--mutate") + 1] if "--mutate" in sys.argv else "none"
    mutate = MUTANT != "none"
    out = sys.argv[sys.argv.index("--out") + 1] if "--out" in sys.argv else f"fuzz-results-{first}.jsonl"
    if "--jobs" in sys.argv:
        jobs = int(sys.argv[sys.argv.index("--jobs") + 1])
    LEAN = L.find()
    RUN.mkdir(parents=True, exist_ok=True)
    if PRELUDE.exists():
        shutil.rmtree(PRELUDE)
    PRELUDE.mkdir(parents=True)
    prelude = L.PRELUDE.read_text()
    if MUTANT == "reason-div-as-overflow":
        prelude = prelude.replace("throw .divisionByZero", "throw .overflow")
    (PRELUDE / "Trellis.lean").write_text(prelude)
    ran = lean_file("Trellis", PRELUDE)
    if ran.returncode:
        sys.exit(ran.stdout + ran.stderr)
    started = time.time()
    counts = {}
    failed = 0
    with open(out, "w") as f, Pool(jobs) as pool:
        for res in pool.imap_unordered(one, [(s, mutate) for s in range(first, first + count)]):
            counts[res["result"]] = counts.get(res["result"], 0) + 1
            f.write(json.dumps(res) + "\n")
            f.flush()
            if res["result"] in FAILURES:
                failed += 1
                print(res["seed"], res["result"], res.get("detail", "")[:300].replace("\n", " | "), flush=True)
    print(json.dumps(counts), f"{time.time() - started:.0f}s", flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
