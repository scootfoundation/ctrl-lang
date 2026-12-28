#!/usr/bin/env python3
"""Compile and run the programs under tests/features/. See tests/README.md.

Usage: python3 tools/run_tests.py [--ctrl] [name ...]    a name is part of feature/test

With --ctrl the programs are compiled by the compiler written in ctrl.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FEATURES = ROOT / "tests/features"
COMPILER = ROOT / "bootstrap/ctrlc.py"
RUNTIME = ROOT / "runtime/ctrl_runtime.c"
CLANG = ["clang", "-O1", "-Wno-override-module"]


def marked_lines(test):
    return {
        (str(path), number)
        for path in test.rglob("*.ctrl")
        for number, line in enumerate(path.read_text(errors="replace").splitlines(), 1)
        if re.search(r"// error: ", line)
    }


def run_test(test, runtime, scratch, compiler):
    """None if the test passes, or what went wrong."""
    name = f"{test.parent.name}-{test.name}"
    llvm = scratch / f"{name}.ll"
    command = [compiler, "build", ROOT / "library", test, llvm] if compiler else [sys.executable, COMPILER, test, "-o", llvm]
    compiled = subprocess.run(command, capture_output=True, text=True, timeout=60)
    # the ctrl compiler has no way to write to stderr, so its errors are on stdout
    errors = compiled.stdout if compiler else compiled.stderr
    expected = test / "expected.txt"
    if not expected.exists():
        found = re.match(r"(.*?):(\d+): ", errors)
        if compiled.returncode == 0:
            return "compiled, but should not"
        if compiled.returncode != 1 or not found or (found[1], int(found[2])) not in marked_lines(test):
            return "wrong error: " + errors.strip()
        return None
    if compiled.returncode:
        return "did not compile: " + (errors + compiled.stderr).strip()[-2000:]
    program = scratch / name
    built = subprocess.run([*CLANG, llvm, runtime, "-o", program, "-lm", "-lpthread"], capture_output=True, text=True)
    if built.returncode:
        return "clang failed: " + built.stderr.strip()[:2000]
    folder = scratch / f"{name}.run"
    if (test / "files").is_dir():
        shutil.copytree(test / "files", folder)
    else:
        folder.mkdir()
    arguments = test / "arguments.txt"
    arguments = arguments.read_text().splitlines() if arguments.exists() else []
    status = test / "status.txt"
    status = int(status.read_text()) if status.exists() else 0
    try:
        ran = subprocess.run([program, *arguments], cwd=folder, capture_output=True, timeout=30)
    except subprocess.TimeoutExpired:
        return "timed out"
    if ran.returncode != status:
        return f"status {ran.returncode}, not {status}: {ran.stderr.decode(errors='replace')[:500]}"
    if ran.stdout != expected.read_bytes():
        return f"printed {ran.stdout.decode(errors='replace')[:500]!r}"
    return None


def main():
    wanted = [argument for argument in sys.argv[1:] if argument != "--ctrl"]
    tests = [
        test
        for test in sorted(FEATURES.glob("*/*"))
        if not wanted or any(w in f"{test.parent.name}/{test.name}" for w in wanted)
    ]
    with tempfile.TemporaryDirectory() as folder:
        scratch = Path(folder)
        runtime = scratch / "runtime.o"
        subprocess.run([*CLANG, "-c", RUNTIME, "-o", runtime], check=True)
        compiler = None
        if "--ctrl" in sys.argv:
            compiler = scratch / "ctrlc"
            subprocess.run([ROOT / "ctrl", ROOT / "compiler", compiler], check=True)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            results = list(pool.map(lambda test: run_test(test, runtime, scratch, compiler), tests))
    failures = [(test, result) for test, result in zip(tests, results) if result]
    for test, result in failures:
        print(f"{test.parent.name}/{test.name}: {result}")
    print(f"{len(tests) - len(failures)} of {len(tests)} tests passed")
    return 1 if failures or not tests else 0


if __name__ == "__main__":
    sys.exit(main())
