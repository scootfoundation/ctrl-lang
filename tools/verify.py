#!/usr/bin/env python3
"""Check the proofs about a program.

    python3 tools/verify.py <folder holding main.trl> [--build <folder>]

The folder holds `claims.trl`, whose exports are what has to be proved, and
`Proofs.lean`, the proofs. The claims are for a person to read; the proofs are
not, and nothing in them is taken on trust. See docs/guide/proofs.md.

`--build` keeps the Lean that is written from the program, to prove against.
"""

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import lean as Lean

MEANING = {"always": "proved: always true, and never stops",
           "holds": "proved: never false; it may stop, as on overflow",
           "none": "not proved",
           "rests": "not proved: the proof rests on"}


def errors(output):
    """Lean's errors, without its warnings."""
    blocks = re.split(r"(?m)^(?=\S+\.lean:\d+:\d+: )", output)
    return "".join(block for block in blocks if ": warning:" not in block.split("\n")[0]).strip()


def verify(source, build):
    lean = Lean.find()
    subprocess.run([Lean.ROOT / "trellis", "--build"], check=True)
    if not (source / "claims.trl").exists():
        sys.exit(f"no {source}/claims.trl")
    problem = Lean.translate(source, build / "Model.lean", [])
    if problem:
        sys.exit(problem)
    claims = re.findall(r"(?m)^-- claim (\S+)$", (build / "Model.lean").read_text())
    if not claims:
        sys.exit(f"{source}/claims.trl exports no claim")
    Lean.prepare(lean, build)
    ran = Lean.run(lean, build, "Model")
    if ran.returncode:
        sys.exit(f"Lean does not accept the translation:\n{errors(ran.stdout)}{ran.stderr}")
    if not (source / "Proofs.lean").exists():
        sys.exit(f"no {source}/Proofs.lean")
    (build / "Proofs.lean").write_text((source / "Proofs.lean").read_text())
    ran = Lean.run(lean, build, "Proofs")
    if ran.returncode:
        sys.exit(f"{source}/Proofs.lean does not check:\n{errors(ran.stdout)}{ran.stderr}")
    # the kernel reads what was compiled again, in case a proof got round it
    ran = subprocess.run([Path(lean).with_name("leanchecker"), "Model", "Proofs"], cwd=build,
                         env=Lean.environment(lean, build), capture_output=True, text=True)
    if ran.returncode:
        sys.exit(f"the kernel rejects the proofs:\n{ran.stdout}{ran.stderr}")
    ran = subprocess.run([lean, "--run", Lean.ROOT / "verify" / "lean" / "Checker.lean", *claims], cwd=build,
                         env=Lean.environment(lean, build), capture_output=True, text=True)
    if ran.returncode:
        sys.exit(ran.stdout + ran.stderr)
    failed = 0
    for claim, line in zip(claims, ran.stdout.splitlines()):
        found, _, rest = line.split(" ", 1)[1].partition(" ")
        print(f"{claim}: {MEANING[found]} {rest}".rstrip())
        failed += found in ("none", "rests")
    return 1 if failed else 0


def main():
    arguments = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    arguments.add_argument("source", type=Path)
    arguments.add_argument("--build", type=Path)
    given = arguments.parse_args()
    if given.build:
        given.build.mkdir(parents=True, exist_ok=True)
        return verify(given.source, given.build.resolve())
    with tempfile.TemporaryDirectory() as folder:
        return verify(given.source, Path(folder))


if __name__ == "__main__":
    sys.exit(main())
