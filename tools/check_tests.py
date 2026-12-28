#!/usr/bin/env python3
"""Check that the test programs are well formed, using the grammar in docs/grammar.md.

This parses them. It does not type check or run them.

Usage: python3 tools/check_tests.py
"""
import re
import sys

from check_grammar import GRAMMAR, ROOT, SyntaxProblem, parse, read_grammar

FEATURES = ROOT / "tests/features"
LIBRARY = ROOT / "library"
MARKER = re.compile(r"// error: ")
# Folders whose errors are found by the lexer or parser.
SYNTAX = "syntax"


def check_source(rules, path, marked_line, expect_failure, problems):
    name = path.relative_to(ROOT)
    try:
        parse(rules, path.read_text(errors="replace"), "Module")
    except SyntaxProblem as problem:
        line = int(str(problem).split()[1].rstrip(":"))
        if not expect_failure or "ambiguous" in str(problem):
            problems.append(f"{name}: {problem}")
        elif line != marked_line:
            problems.append(f"{name}: fails to parse on line {line}, but line {marked_line} is marked")
        return
    if expect_failure:
        problems.append(f"{name}: parses, but should not")


def main():
    rules = read_grammar(GRAMMAR.read_text())
    problems = []
    for path in sorted(LIBRARY.rglob("*.ctrl")):
        check_source(rules, path, None, False, problems)
    kinds, count = {}, 0
    for feature in sorted(FEATURES.iterdir()):
        kinds[feature.name] = set()
        for test in sorted(feature.iterdir()):
            count += 1
            sources = sorted(test.rglob("*.ctrl"))
            marked = [
                (path, number)
                for path in sources
                for number, line in enumerate(path.read_text(errors="replace").splitlines(), 1)
                if MARKER.search(line)
            ]
            runs = (test / "expected.txt").exists()
            kinds[feature.name].add("runs" if runs else "fails")
            if not (test / "main.ctrl").exists():
                problems.append(f"{test.name}: no main.ctrl")
            if len(marked) != (0 if runs else 1):
                problems.append(f"{feature.name}/{test.name}: {len(marked)} error markers")
            for path in sources:
                line = next((number for marked_path, number in marked if marked_path == path), None)
                check_source(rules, path, line, feature.name == SYNTAX and line is not None, problems)
    for feature, found in kinds.items():
        # `syntax` only rejects, and every running program covers its accepting side.
        wanted = {"fails"} if feature == SYNTAX else {"runs", "fails"}
        if wanted - found:
            problems.append(f"{feature}: no program that {' or '.join(sorted(wanted - found))}")
    print("\n".join(problems))
    print(f"{count} tests in {len(kinds)} features, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
