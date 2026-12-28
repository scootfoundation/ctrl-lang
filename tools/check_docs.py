#!/usr/bin/env python3
"""Compile and run every example in docs/guide/.

Each ```typescript block is a module. Blocks gather until the `main` module,
which makes a program. A ```text block after it is what the program prints,
and a `// error: message` comment says it must not compile. A ```c block before
`main` is the program's native code. A program for a web page is only compiled.

"""

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
FENCE = re.compile(r"^```(typescript|text|c)\n(.*?)^```$", re.M | re.S)


def run(modules, output, native):
    with tempfile.TemporaryDirectory() as folder:
        for name, source in modules.items():
            pathlib.Path(folder, name + ".trl").write_text(source)
        # any example may use the libraries here
        pathlib.Path(folder, "library.paths").write_text(f"{ROOT / 'libraries'}\n")
        for at, source in enumerate(native):
            pathlib.Path(folder, f"native{at}.c").write_text(source)
        program = str(pathlib.Path(folder, "program"))
        built = subprocess.run([ROOT / "trellis", folder, program], capture_output=True, text=True)
        wanted = re.search(r"// error: (.*)", "".join(modules.values()))
        if wanted:
            said = built.stdout + built.stderr
            return None if built.returncode and wanted[1] in said else f"expected the error {wanted[1]!r}: {said}"
        if built.returncode:
            return "did not compile: " + built.stdout + built.stderr
        ran = subprocess.run([program], capture_output=True, text=True, timeout=60)
        if "module standard/browser" in "".join(modules.values()):
            return None   # it runs only on a web page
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
    count, problems = 0, []
    for page in sorted((ROOT / "docs/guide").glob("*.md")):
        blocks = FENCE.findall(page.read_text())
        problems += unmatched(page)
        modules, native = {}, []
        for at, (kind, body) in enumerate(blocks):
            if kind == "c":
                native.append(body)
            if kind != "typescript":
                continue
            found = re.match(r"(?:trusted )?(?:pure|state|shell) module (\w+)", body)
            if not found:
                problems.append(f"{page.name}: a block does not start with a module line")
                continue
            modules[found[1]] = body
            if found[1] == "main":
                following = blocks[at + 1] if at + 1 < len(blocks) else None
                output = following[1] if following and following[0] == "text" else None
                problem = run(modules, output, native)
                count += 1
                if problem:
                    problems.append(f"{page.name}, example {count}: {problem}")
                modules, native = {}, []
        if modules:
            problems.append(f"{page.name}: modules with no main after them")
    # the programs in examples/, some of which the site publishes
    for folder in sorted((ROOT / "examples").iterdir()):
        with tempfile.TemporaryDirectory() as out:
            built = subprocess.run([ROOT / "trellis", folder, pathlib.Path(out, "program")], capture_output=True, text=True)
        if built.returncode:
            problems.append(f"examples/{folder.name}: {built.stdout}{built.stderr}")
    print("\n".join(problems + [f"{count} examples, {len(problems)} problems"]))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
