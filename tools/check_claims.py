#!/usr/bin/env python3
"""Try the claims under verify/claims/, which have no proofs yet.

    python3 tools/check_claims.py

For each folder: the claims give no `false` on the sample inputs `main.trl` has,
and each of the faults in `mutants.json`, put into a copy of the compiler's
module, makes the claim it names give `false`. Every claim has to be named by
one, so that none holds whatever the code does. With Lean to hand (see
docs/guide/proofs.md), the claims are also written as Lean and Lean has to take
them, so that they can be proved.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import lean as Lean


def falses(folder, out):
    """The claims that gave `false` when the program in `folder` was run."""
    built = subprocess.run([Lean.ROOT / "trellis", folder, out], capture_output=True, text=True)
    if built.returncode:
        sys.exit(f"{folder} does not build:\n{built.stdout}{built.stderr}")
    ran = subprocess.run([out], capture_output=True, text=True, timeout=120)
    if ran.returncode or not ran.stdout.endswith("done\n"):
        return {"(stopped)"}
    return set(re.findall(r"(?m)^false: (\S+)", ran.stdout))


def check(source, lean, scratch):
    problems = []
    claims = re.search(r"exports\s+([^;]+);", (source / "claims.trl").read_text()).group(1)
    claims = [name.strip() for name in claims.split(",")]
    failed = falses(source, scratch / "real")
    problems += [f"{claim} is false of the compiler as it is" for claim in sorted(failed)]

    mutants = json.loads((source / "mutants.json").read_text())
    problems += [f"no fault is given for {claim}"
                 for claim in claims if claim not in [m["claim"] for m in mutants]]
    for number, mutant in enumerate(mutants):
        folder = scratch / str(number)
        shutil.copytree(source, folder)  # follows the links: these are copies
        module = folder / mutant["file"]
        text = module.read_text()
        if text.count(mutant["old"]) != 1:
            problems.append(f"fault {number} does not match {mutant['file']} exactly once")
            continue
        module.write_text(text.replace(mutant["old"], mutant["new"]))
        if mutant["claim"] not in falses(folder, scratch / f"mutant{number}"):
            problems.append(f"{mutant['claim']} does not catch fault {number}: {mutant['new']!r}")

    if lean:
        build = scratch / "lean"
        build.mkdir()
        problem = Lean.translate(source, build / "Model.lean", [])
        if not problem:
            Lean.prepare(lean, build)
            ran = Lean.run(lean, build, "Model")
            problem = (ran.stdout + ran.stderr) if ran.returncode else None
        if problem:
            problems.append(f"the claims cannot be written as Lean:\n{problem[:2000]}")

    print(f"{source.name}: {len(claims)} claims, {len(mutants)} faults, {len(problems)} problems")
    for problem in problems:
        print(f"  {problem}")
    return len(problems)


def main():
    subprocess.run([Lean.ROOT / "trellis", "--build"], check=True)
    found = os.environ.get("LEAN") or shutil.which("lean")
    lean = Lean.find() if found else None
    if not lean:
        print("no Lean: the claims are not written as Lean")
    total = 0
    for source in sorted((Lean.ROOT / "verify" / "claims").iterdir()):
        if source.is_dir():
            with tempfile.TemporaryDirectory() as scratch:
                total += check(source, lean, Path(scratch))
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
