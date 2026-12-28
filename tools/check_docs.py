#!/usr/bin/env python3
"""Compile and run every example in docs/guide/.

Each ```typescript block is a module. Blocks gather until the `main` module,
which makes a program. A ```text block after it is what the program prints,
and a `// error: message` comment says it must not compile. A program for a web
page is only compiled.

A walkthrough steps through the program before it, so each step has to name one
line of it, and together the steps have to print what the program prints.
"""

import json
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
FENCE = re.compile(r"^```(typescript|text)\n(.*?)^```$", re.M | re.S)


def run(modules, output):
    with tempfile.TemporaryDirectory() as folder:
        for name, source in modules.items():
            pathlib.Path(folder, name + ".ctrl").write_text(source)
        program = str(pathlib.Path(folder, "program"))
        built = subprocess.run([ROOT / "ctrl", folder, program], capture_output=True, text=True)
        wanted = re.search(r"// error: (.*)", "".join(modules.values()))
        if wanted:
            said = built.stdout + built.stderr
            return None if built.returncode and wanted[1] in said else f"expected the error {wanted[1]!r}: {said}"
        if built.returncode:
            return "did not compile: " + built.stdout + built.stderr
        ran = subprocess.run([program], capture_output=True, text=True, timeout=60)
        if "from module browser" in "".join(modules.values()):
            return None   # it runs only on a web page
        if output is None:
            return "no ```text block says what it prints"
        return None if ran.returncode == 0 and ran.stdout == output else f"printed {ran.stdout!r} {ran.stderr}"


def check_walkthroughs(page):
    text = page.read_text()
    steps = json.loads((ROOT / "docs/guide/assets/walkthroughs.json").read_text())
    problems = []
    for place in re.finditer(r'class="walkthrough" data-name="(\w+)"', text):
        name = place[1]
        before = FENCE.findall(text[:place.start()])
        source = [body for kind, body in before if kind == "typescript"][-1]
        printed = before[-1][1] if before[-1][0] == "text" else ""
        for step in steps.get(name, []):
            # a line may come up twice, but only as the same text
            found = {line.strip() for line in source.splitlines() if step["at"] in line}
            if len(found) != 1:
                problems.append(f"{page.name}, walkthrough {name}: {step['at']!r} is not one line of the example")
        said = "".join(step.get("print", "") for step in steps.get(name, []))
        if name not in steps or said != printed:
            problems.append(f"{page.name}, walkthrough {name}: prints {said!r}, the example {printed!r}")
    return problems


def main():
    count, problems = 0, []
    for page in sorted((ROOT / "docs/guide").glob("*.md")):
        problems += check_walkthroughs(page)
        blocks = FENCE.findall(page.read_text())
        modules = {}
        for at, (kind, body) in enumerate(blocks):
            if kind != "typescript":
                continue
            found = re.match(r"(?:pure|state|shell) module (\w+)", body)
            if not found:
                problems.append(f"{page.name}: a block does not start with a module line")
                continue
            modules[found[1]] = body
            if found[1] == "main":
                following = blocks[at + 1] if at + 1 < len(blocks) else None
                output = following[1] if following and following[0] == "text" else None
                problem = run(modules, output)
                count += 1
                if problem:
                    problems.append(f"{page.name}, example {count}: {problem}")
                modules = {}
        if modules:
            problems.append(f"{page.name}: modules with no main after them")
    # the programs in examples/, some of which the site publishes
    for folder in sorted((ROOT / "examples").iterdir()):
        with tempfile.TemporaryDirectory() as out:
            built = subprocess.run([ROOT / "ctrl", folder, pathlib.Path(out, "program")], capture_output=True, text=True)
        if built.returncode:
            problems.append(f"examples/{folder.name}: {built.stdout}{built.stderr}")
    print("\n".join(problems + [f"{count} examples, {len(problems)} problems"]))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
