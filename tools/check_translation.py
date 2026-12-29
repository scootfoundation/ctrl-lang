#!/usr/bin/env python3
"""Check that what `trellisc lean` writes does what the compiled program does.

    python3 tools/check_translation.py [name...]

Each folder of tests/lean/ is a program whose `cases.report` gives the lines
that `main` prints. It is compiled and run, and its translation is run by Lean,
and the two must print the same, or both stop. A folder with `error.txt` is a
program that must not be translated, with that in the message.

It then checks the proofs of verify/examples/. With no `lean` to be had, this
says so and fails. See docs/guide/proofs.md.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

import lean as Lean

CASES = Lean.ROOT / "tests" / "lean"
RUNNER = """import Model
def main : IO Unit :=
  match («cases».«report» ()).run with
  | some (.ok lines) => for line in lines do IO.println (String.fromUTF8! (ByteArray.mk line.toArray))
  | _ => IO.println "stopped"
#eval main
"""


def check(lean, case, scratch):
    build = scratch / case.name
    build.mkdir()
    problem = Lean.translate(case, build / "Model.lean", ["=cases.report"])
    refusal = case / "error.txt"
    if refusal.exists():
        expected = refusal.read_text().strip()
        return None if problem and expected in problem else f"not refused with {expected!r}: {problem}"
    if problem:
        return problem
    built = subprocess.run([Lean.ROOT / "trellis", case, build / "program"], capture_output=True, text=True)
    if built.returncode:
        return "did not compile: " + built.stdout + built.stderr
    ran = subprocess.run([build / "program"], capture_output=True, text=True, timeout=30)
    if ran.returncode not in (0, 2):
        return f"status {ran.returncode}: {ran.stderr}"
    compiled = "stopped\n" if ran.returncode == 2 else ran.stdout
    Lean.prepare(lean, build)
    model = Lean.run(lean, build, "Model")
    if model.returncode:
        return "Lean does not accept the translation:\n" + model.stdout[:3000]
    (build / "Run.lean").write_text(RUNNER)
    evaluated = Lean.run(lean, build, "Run")
    if evaluated.returncode:
        return "Lean could not run it:\n" + evaluated.stdout[:3000]
    if evaluated.stdout != compiled:
        return f"compiled printed {compiled!r}\nLean printed {evaluated.stdout!r}"
    return None


def main():
    lean = Lean.find()
    subprocess.run([Lean.ROOT / "trellis", "--build"], check=True)
    cases = [case for case in sorted(CASES.iterdir())
             if not sys.argv[1:] or any(word in case.name for word in sys.argv[1:])]
    failures = 0
    with tempfile.TemporaryDirectory() as folder:
        for case in cases:
            result = check(lean, case, Path(folder))
            if result:
                failures += 1
                print(f"{case.name}: {result}")
    print(f"{len(cases) - failures} of {len(cases)} translations passed")
    for example in sorted((Lean.ROOT / "verify" / "examples").iterdir()):
        if sys.argv[1:] and not any(word in example.name for word in sys.argv[1:]):
            continue
        proved = subprocess.run([sys.executable, Lean.ROOT / "tools" / "verify.py", example],
                                capture_output=True, text=True)
        if proved.returncode:
            failures += 1
            print(f"{example.name}: {proved.stdout}{proved.stderr}")
        else:
            print(proved.stdout, end="")
    return 1 if failures or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
