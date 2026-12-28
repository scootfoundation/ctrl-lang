#!/usr/bin/env python3
"""Check docs/grammar.md against the reference's examples and tests/grammar/cases.txt.

The rules are read from the ```ebnf blocks in the grammar itself. Every parse is
counted, so an input with two readings is reported as ambiguous. This is a check on
the grammar, not the compiler's parser.

Usage: python3 tools/check_grammar.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "docs/grammar.md"
REFERENCE = ROOT / "docs/reference.md"
CASES = ROOT / "tests/grammar/cases.txt"
OUTSIDE = ROOT / "tests/grammar/outside.txt"

RESERVED = set(
    "module exports import from type external effect query mutation pause once where is final uses try handle "
    "resume mutable on do if else match then return true false "
    "using trusted".split()
)
TERMINALS = {
    "lowerName", "upperName", "integerLiteral", "numberLiteral", "stringLiteral", "indexOpen", "templateText",
    "tagName", "attributeName", "markupText",
}

TOKEN = re.compile(
    r"""(?P<space>\s+|//[^\n]*)
      | (?P<numberLiteral>[0-9]+\.[0-9]+)
      | (?P<integerLiteral>[0-9]+)
      | (?P<stringLiteral>"(?:[^"\\\n]|\\[nrt"\\])*")
      | (?P<lowerName>[a-z][A-Za-z0-9]*)
      | (?P<upperName>[A-Z][A-Za-z0-9]*)
      | (?P<symbol>\.\.\.|=>|\|>|==|!=|<=|>=|&&|\|\||[(){}\[\]<>,;:.=|+\-*/%!_`])""",
    re.VERBOSE,
)


class SyntaxProblem(Exception):
    def __init__(self, message, token, line):
        super().__init__(f"line {line}: {message}")
        self.token = token


# what a template holds up to its closing backtick or next ${
TEMPLATE_TEXT = re.compile(r"""(?:[^`\\$]|\\[nrt"\\`$]|\$(?!\{))*""")


# between the tags of an html block, and inside one
MARKUP_TEXT = re.compile(r"""(?:[^`<{\\$]|\\[nrt"\\`$<{}]|\$(?!\{))*""")
TAG = re.compile(r"""(?P<space>\s+)|(?P<attributeName>[a-z][A-Za-z0-9]*)|(?P<stringLiteral>"(?:[^"\\\n]|\\[nrt"\\])*")
    |(?P<symbol>/>|[={>])""", re.VERBOSE)
CLOSING = re.compile(r"</([a-z][A-Za-z0-9]*)>")
OPENING = re.compile(r"<([a-z][A-Za-z0-9]*)")


def markup(source, at, line, tokens, holes, mode):
    """Read an html block from `at`, in `mode` "content" or "tag", up to a value or its end."""
    while True:
        if mode == "tag":
            found = TAG.match(source, at)
            if not found:
                raise SyntaxProblem("a tag holds attributes and ends in > or />", source[at:at + 1], line)
            kind, text, at = found.lastgroup, found.group(), found.end()
            line += text.count("\n")
            if kind == "space":
                continue
            tokens.append((kind, text, line))
            if text == "{":
                holes.append([0, "tag"])
                return at, line
            if text in (">", "/>"):
                mode = "content"
            continue
        words = MARKUP_TEXT.match(source, at).group()
        if any(part.strip() for part in words.split("\n")) or (words and "\n" not in words):
            tokens.append(("markupText", words, line))
        line += words.count("\n")
        at += len(words)
        if source.startswith("`", at):
            tokens.append(("symbol", "`", line))
            return at + 1, line
        for opener in ("${", "{"):
            if source.startswith(opener, at):
                tokens.append(("symbol", opener, line))
                holes.append([0, "content"])
                return at + len(opener), line
        if closing := CLOSING.match(source, at):
            tokens.extend([("symbol", "</", line), ("tagName", closing[1], line), ("symbol", ">", line)])
            at = closing.end()
        elif opening := OPENING.match(source, at):
            tokens.extend([("symbol", "<", line), ("tagName", opening[1], line)])
            at, mode = opening.end(), "tag"
        else:
            raise SyntaxProblem("this html block is not closed", "`", line)


def tokenize(source):
    """Return (kind, text, line) triples, ending with an "end" token."""
    tokens, at, line, touching = [], 0, 1, False
    holes = []  # for each value being read, the number of { open inside it and what comes after it
    while at < len(source):
        found = TOKEN.match(source, at)
        if not found:
            raise SyntaxProblem(f"unexpected character {source[at]!r}", source[at], line)
        kind, text = found.lastgroup, found.group()
        if kind != "space":
            if kind == "lowerName" and text in RESERVED:
                kind = "reserved"
            if text == "[" and touching and (tokens[-1][0] == "lowerName" or tokens[-1][1] in (")", "]")):
                kind = "indexOpen"
            tokens.append((kind, text, line))
            starts = text == "`"
            if starts and touching and tokens[-2][:2] == ("lowerName", "html"):
                at, line = markup(source, found.end(), line, tokens, holes, "content")
                touching = tokens[-1][1] == "`"
                continue
            if holes and text == "{":
                holes[-1][0] += 1
            elif holes and text == "}":
                if holes[-1][0] == 0:
                    back = holes.pop()[1]
                    if back != "template":
                        at, line = markup(source, found.end(), line, tokens, holes, back)
                        touching = tokens[-1][1] == "`"
                        continue
                    starts = True
                else:
                    holes[-1][0] -= 1
            if starts:
                body = TEMPLATE_TEXT.match(source, found.end()).group()
                tokens.append(("templateText", body, line))
                line += body.count("\n")
                end = found.end() + len(body)
                closer = "`" if source.startswith("`", end) else "${"
                if not source.startswith(closer, end):
                    raise SyntaxProblem("this template is not closed", "`", line)
                tokens.append(("symbol", closer, line))
                if closer == "${":
                    holes.append([0, "template"])
                at, touching = end + len(closer), closer == "`"
                continue
        touching = kind != "space"
        line += text.count("\n")
        at = found.end()
    return tokens + [("end", "end of input", line)]


def read_grammar(markdown):
    """Parse the ```ebnf blocks into {rule name: expression}."""
    text = "\n".join(re.findall(r"^```ebnf\n(.*?)^```", markdown, re.M | re.S))
    words = re.findall(r'"[^"]*"|\w+|\S', text)
    at = 0

    def choice():
        nonlocal at
        options = [sequence()]
        while words[at] == "|":
            at += 1
            options.append(sequence())
        return options[0] if len(options) == 1 else ("choice", options)

    def sequence():
        nonlocal at
        parts = []
        while words[at] not in ("|", ";", ")", "]", "}"):
            word = words[at]
            at += 1
            if word in "([{":
                inner = choice()
                if words[at] != {"(": ")", "[": "]", "{": "}"}[word]:
                    sys.exit(f"grammar: unbalanced {word} near {words[at - 3:at + 1]}")
                at += 1
                parts.append({"(": inner, "[": ("optional", inner), "{": ("repeat", inner)}[word])
            elif word.startswith('"'):
                parts.append(("literal", word[1:-1]))
            else:
                parts.append(("name", word))
        return ("sequence", parts)

    rules = {}
    while at < len(words):
        name = words[at]
        if words[at + 1] != "=" or name in rules:
            sys.exit(f"grammar: bad or repeated rule {name}")
        at += 2
        rules[name] = choice()
        if words[at] != ";":
            sys.exit(f"grammar: rule {name} does not end in ;")
        at += 1
    check_names(rules)
    return rules


def check_names(rules):
    used = set()

    def walk(node):
        kind, value = node
        if kind == "name":
            used.add(value)
        elif kind in ("choice", "sequence"):
            for part in value:
                walk(part)
        elif kind != "literal":
            walk(value)

    for body in rules.values():
        walk(body)
    if missing := used - set(rules) - TERMINALS:
        sys.exit(f"grammar: undefined names {sorted(missing)}")
    if unused := set(rules) - used - {"Module"}:
        sys.exit(f"grammar: unused rules {sorted(unused)}")


class Parser:
    """Finds every parse of a token list. The grammar must have no left recursion."""

    def __init__(self, rules, tokens):
        self.rules, self.tokens = rules, tokens
        self.memo, self.furthest = {}, 0

    def ends(self, node, start):
        """Return {end position: (number of parses, one parse as a list of children)}."""
        key = (id(node), start)
        if key not in self.memo:
            self.memo[key] = self.compute(node, start)
        return self.memo[key]

    def compute(self, node, start):
        kind, value = node
        if kind == "literal" or kind == "name" and value in TERMINALS:
            token_kind, text, _ = self.tokens[start]
            if kind == "name":
                matches = token_kind == value
            else:
                matches = text == value and token_kind not in ("stringLiteral", "indexOpen", "end")
            if matches:
                return {start + 1: (1, [text])}
            self.furthest = max(self.furthest, start)
            return {}
        if kind == "name":
            found = self.ends(self.rules[value], start)
            return {end: (count, [(value, children)]) for end, (count, children) in found.items()}
        results = {}
        if kind == "choice":
            for option in value:
                merge(results, self.ends(option, start))
        elif kind == "optional":
            merge(results, {start: (1, [])})
            merge(results, self.ends(value, start))
        elif kind == "sequence":
            results = {start: (1, [])}
            for part in value:
                results = self.extend(results, part)
        elif kind == "repeat":
            layer = {start: (1, [])}
            while layer:
                merge(results, layer)
                layer = self.extend(layer, value)
        return results

    def extend(self, prefixes, node):
        results = {}
        for middle, (count, children) in prefixes.items():
            for end, (more, rest) in self.ends(node, middle).items():
                merge(results, {end: (count * more, children + rest)})
        return results


def merge(into, found):
    for end, (count, children) in found.items():
        before = into.get(end)
        into[end] = (before[0] + count, before[1]) if before else (count, children)


def parse(rules, source, *starts):
    """Parse source as a sequence of the start rules' names, or raise SyntaxProblem."""
    tokens = tokenize(source)
    parser = Parser(rules, tokens)
    start = ("sequence", [("repeat", ("name", s[:-1])) if s.endswith("*") else ("name", s) for s in starts])
    last = len(tokens) - 1
    found = parser.ends(start, 0)
    if last not in found:
        # A shorter parse may stop before the furthest token that was tried.
        at = max([parser.furthest, *found])
        _, text, line = tokens[at]
        raise SyntaxProblem(f"unexpected {text!r}", text, line)
    count, tree = found[last]
    if count > 1:
        raise SyntaxProblem(f"ambiguous, {count} parses", "", 1)
    return tree


def grouping(node):
    """Show how operators group, as in (1 + (2 * 3))."""
    if isinstance(node, str):
        return node
    name, children = node
    parts = [grouping(child) for child in children]
    if len(parts) == 1:
        return parts[0]
    if name in ("Pipe", "Or", "And", "Compare", "Sum", "Product", "Unary"):
        return "(" + " ".join(parts) + ")"
    return "".join(parts)


def check_reference(rules, problems):
    """Each example must parse, or be listed in outside.txt with the token it stops at."""
    outside = {}
    for number, line in enumerate(OUTSIDE.read_text().splitlines(), 1):
        if line and not line.startswith("#"):
            stops_at, first_line = line.split(None, 1)
            if first_line in outside:
                problems.append(f"outside.txt:{number}: repeated")
            outside[first_line] = stops_at
    parsed = 0
    text = REFERENCE.read_text()
    for block in re.finditer(r"^```typescript\n(.*?)^```", text, re.M | re.S):
        source = block.group(1)
        first_line = source.split("\n", 1)[0]
        where = f"reference.md:{text.count(chr(10), 0, block.start()) + 2}"
        expected = outside.pop(first_line, None)
        starts = ["Module"] if re.search(r"^(?:trusted )?\w+ module .* exports", source, re.M) else ["Declaration*"]
        try:
            parse(rules, source, *starts)
        except SyntaxProblem as problem:
            if expected is None:
                problems.append(f"{where}: {problem} in example: {first_line}")
            elif problem.token != expected:
                problems.append(f"{where}: stops at {problem.token!r}, not {expected!r}: {first_line}")
            continue
        parsed += 1
        if expected is not None:
            problems.append(f"{where}: listed as outside the subset, but parses: {first_line}")
    problems += [f"outside.txt: no such example: {first_line}" for first_line in outside]
    return parsed


def check_cases(rules, problems):
    """Lines are `Rule | source`, `Rule | source ==> grouping` or `Rule ! source that must fail`."""
    count = 0
    for number, line in enumerate(CASES.read_text().splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        count += 1
        rule, mark, source = line.split(None, 2)
        source, _, expected = source.partition(" ==> ")
        try:
            tree = parse(rules, source, rule)
        except SyntaxProblem as problem:
            if mark != "!" or "ambiguous" in str(problem):
                problems.append(f"cases.txt:{number}: {problem} in {source}")
            continue
        if mark == "!":
            problems.append(f"cases.txt:{number}: should not parse: {source}")
        elif expected and grouping(tree[0]) != expected:
            problems.append(f"cases.txt:{number}: grouped as {grouping(tree[0])}, not {expected}")
    return count


def main():
    rules = read_grammar(GRAMMAR.read_text())
    problems = []
    parsed = check_reference(rules, problems)
    cases = check_cases(rules, problems)
    print("\n".join(problems))
    print(f"{len(rules)} rules, {parsed} reference examples parsed, {cases} cases, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
