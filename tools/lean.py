"""Finding Lean and running it, for tools/verify.py and tools/check_translation.py."""

import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PRELUDE = ROOT / "verify" / "lean" / "Trellis.lean"
VERSION = (ROOT / "verify" / "lean" / "lean-toolchain").read_text().strip().split(":v")[1]


def find():
    """The `lean` of the pinned version: from LEAN, or on the PATH."""
    lean = os.environ.get("LEAN") or shutil.which("lean")
    if not lean:
        sys.exit(f"Lean {VERSION} is needed: put `lean` on the PATH or set LEAN. See docs/guide/proofs.md.")
    version = subprocess.run([lean, "--version"], capture_output=True, text=True).stdout
    if f"version {VERSION}," not in version:
        sys.exit(f"Lean {VERSION} is needed, not: {version.strip()}")
    return lean


def environment(lean, build):
    path = f"{Path(lean).parent}{os.pathsep}{os.environ.get('PATH', '')}"
    return {**os.environ, "PATH": path, "LEAN_PATH": str(build)}


def run(lean, build, name):
    """Check `<build>/<name>.lean`, and keep what it defines for later imports."""
    return subprocess.run([lean, f"{name}.lean", "-o", f"{name}.olean"], cwd=build,
                          env=environment(lean, build), capture_output=True, text=True)


def translate(source, out, claims):
    """Write the Lean for `claims` of the program in `source`. Gives the error, if any."""
    made = subprocess.run([ROOT / "build" / "trellisc", "lean", ROOT / "library", source, out, *claims],
                          capture_output=True, text=True)
    return None if made.returncode == 0 else (made.stdout + made.stderr).strip()


def prepare(lean, build):
    shutil.copy(PRELUDE, build / "Trellis.lean")
    ran = run(lean, build, "Trellis")
    if ran.returncode:
        sys.exit(ran.stdout + ran.stderr)
