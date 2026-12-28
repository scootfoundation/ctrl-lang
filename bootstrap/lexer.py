"""Source text to tokens. The rules are under "Tokens" in docs/grammar.md."""
import re
from dataclasses import dataclass

from errors import CompileError

RESERVED = set(
    "module exports import from type external effect query mutation final uses try handle "
    "resume mutable on do if else match then return true false".split()
)
UNSUPPORTED = {"pause", "once", "using", "where", "is", "trusted"}

TOKEN = re.compile(
    r"""(?P<space>[ \t\r\n]+|//[^\n]*)
      | (?P<number>[0-9]+\.[0-9]+)
      | (?P<integer>[0-9]+)
      | (?P<string>"(?:[^"\\\n]|\\.)*")
      | (?P<lower>[a-z][A-Za-z0-9]*)
      | (?P<upper>[A-Z][A-Za-z0-9]*)
      | (?P<symbol>\.\.\.|=>|\|>|==|!=|<=|>=|&&|\|\||[(){}\[\]<>,;:.=|+\-*/%!_])""",
    re.VERBOSE,
)
ESCAPES = {"n": "\n", "r": "\r", "t": "\t", '"': '"', "\\": "\\"}


@dataclass
class Token:
    kind: str  # number, integer, string, lower, upper, word, symbol, index or end
    text: str
    line: int


def unescape(path, line, body):
    def replace(found):
        if found.group(1) not in ESCAPES:
            raise CompileError(path, line, f"unknown escape \\{found.group(1)}")
        return ESCAPES[found.group(1)]

    return re.sub(r"\\(.)", replace, body)


def tokenize(path, source):
    tokens, at, line, touching = [], 0, 1, False
    while at < len(source):
        found = TOKEN.match(source, at)
        if not found:
            raise CompileError(path, line, f"unexpected character {source[at]!r}")
        kind, text = found.lastgroup, found.group()
        if kind != "space":
            if kind == "lower" and text in UNSUPPORTED:
                raise CompileError(path, line, f"{text} is not supported yet")
            if kind == "lower" and text in RESERVED:
                kind = "word"
            if kind == "string":
                text = unescape(path, line, text[1:-1])
            # `[` touching a name, `)` or `]` reads an element.
            if found.group() == "[" and touching and (tokens[-1].kind == "lower" or tokens[-1].text in (")", "]") and tokens[-1].kind != "string"):
                kind = "index"
            tokens.append(Token(kind, text, line))
        touching = kind != "space"
        line += found.group().count("\n")
        at = found.end()
    tokens.append(Token("end", "end of file", line))
    return tokens
