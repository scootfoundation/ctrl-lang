#!/usr/bin/env python3
"""Compile and run every example in docs/guide/.

Each ```typescript block is a module. Blocks gather until the `main` module,
which makes a program with any blocks that follow it directly. A ```text block after them is what the program prints,
and a `// error: message` comment says it must not compile. A ```c block before
`main` is the program's native code. A program for a web page is only compiled,
since `./trellis` refuses to build it as a native one.

"""

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
FENCE = re.compile(r"^```(typescript|text|c)\n(.*?)^```$", re.M | re.S)
MODULE = re.compile(r"(?:trusted )?(?:pure|state|shell) module (\w+)")
BETWEEN = re.compile(r"(?:\s|<!--[^\n]*-->)*")   # nothing that parts two blocks


def compile_web(folder, out):
    """What `./trellis --web` runs first: enough to check a program for a page."""
    return [ROOT / "build" / "trellisc", "build", ROOT / "library", folder, f"{out}.ll"]


def run(modules, output, native):
    with tempfile.TemporaryDirectory() as folder:
        for name, source in modules.items():
            pathlib.Path(folder, name + ".trl").write_text(source)
        # any example may use the libraries here
        pathlib.Path(folder, "library.paths").write_text(f"{ROOT / 'libraries'}\n")
        for at, source in enumerate(native):
            pathlib.Path(folder, f"native{at}.c").write_text(source)
        program = str(pathlib.Path(folder, "program"))
        web = "module standard/browser" in "".join(modules.values())
        built = subprocess.run(compile_web(folder, program) if web else [ROOT / "trellis", folder, program],
                               capture_output=True, text=True)
        wanted = re.search(r"// error: (.*)", "".join(modules.values()))
        if wanted:
            said = built.stdout + built.stderr
            return None if built.returncode and wanted[1] in said else f"expected the error {wanted[1]!r}: {said}"
        if built.returncode:
            return "did not compile: " + built.stdout + built.stderr
        if "claims" in modules:   # building leaves it out; writing it as Lean checks it
            model = str(pathlib.Path(folder, "Model.lean"))
            said = subprocess.run([ROOT / "build" / "trellisc", "lean", ROOT / "library", folder, model],
                                  capture_output=True, text=True)
            if said.returncode:
                return "the claims did not check: " + said.stdout + said.stderr
        if web:
            return None   # it runs only on a web page
        ran = subprocess.run([program], capture_output=True, text=True, timeout=60)
        if output is None:
            return "no ```text block says what it prints"
        return None if ran.returncode == 0 and ran.stdout == output else f"printed {ran.stdout!r} {ran.stderr}"


def unmatched(page):
    """`<!-- vary: ... -->` and `<!-- note: ... -->` comments whose text is not in the block after them."""
    problems = []
    for found in re.finditer(r"^<!-- vary: ([^\n]*?)«([^\n]*)»([^\n]*?) -->\n(?=(?:<!--[^\n]*-->\n|\n)*```(?:typescript|trellis)\n((?s:.*?))^```$)", page.read_text(), re.M):
        before, choices, after, block = found.groups()
        if before + choices.split("|")[0] + after not in block:
            problems.append(f"{page.name}: nothing to vary for {before}{choices}{after}")
    for found in re.finditer(r"^<!-- note: «(.*?)» [^\n]*-->\n(?=(?:<!--[^\n]*-->\n|\n)*```(?:typescript|trellis)\n((?s:.*?))^```$)", page.read_text(), re.M):
        if found[1] not in found[2]:
            problems.append(f"{page.name}: no line to note for {found[1]}")
    return problems


def main():
    subprocess.run([ROOT / "trellis", "--build"], check=True)
    count, problems = 0, []
    for page in sorted((ROOT / "docs/guide").glob("*.md")):
        text = page.read_text()
        blocks = list(FENCE.finditer(text))
        problems += unmatched(page)
        modules, native, at = {}, [], 0
        while at < len(blocks):
            kind, body = blocks[at].groups()
            at += 1
            if kind == "c":
                native.append(body)
            if kind != "typescript":
                continue
            found = MODULE.match(body)
            if not found:
                problems.append(f"{page.name}: a block does not start with a module line")
                continue
            modules[found[1]] = body
            if found[1] != "main":
                continue
            while at < len(blocks) and blocks[at][1] == "typescript" and BETWEEN.fullmatch(text, blocks[at - 1].end(), blocks[at].start()):
                after = MODULE.match(blocks[at][2])
                if not after or after[1] == "main":
                    break
                modules[after[1]] = blocks[at][2]
                at += 1
            output = blocks[at][2] if at < len(blocks) and blocks[at][1] == "text" else None
            problem = run(modules, output, native)
            count += 1
            if problem:
                problems.append(f"{page.name}, example {count}: {problem}")
            modules, native = {}, []
        if modules:
            problems.append(f"{page.name}: modules with no main")
    # the programs in examples/, some of which the site publishes
    for folder in sorted((ROOT / "examples").iterdir()):
        with tempfile.TemporaryDirectory() as out:
            program = pathlib.Path(out, "program")
            web = any("module standard/browser" in one.read_text() for one in folder.rglob("*.trl"))
            built = subprocess.run(compile_web(folder, program) if web else [ROOT / "trellis", folder, program],
                                   capture_output=True, text=True)
        if built.returncode:
            problems.append(f"examples/{folder.name}: {built.stdout}{built.stderr}")
    print("\n".join(problems + [f"{count} examples, {len(problems)} problems"]))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
