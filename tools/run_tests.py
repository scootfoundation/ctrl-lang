#!/usr/bin/env python3
"""Compile and run the programs under tests/features/. See tests/README.md.

Usage: python3 tools/run_tests.py [name ...]    a name is part of feature/test

Each program runs with a runtime that stops if a released object is touched, and
fails if anything is left unreleased when it ends. With no names it also checks
that the compiler rebuilds itself identically.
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
COMPILER = ROOT / "build/trellisc"
LIBRARY = ROOT / "library"
RUNTIME = ROOT / "runtime/trellis_runtime.c"
CLANG = ["clang", "-O2", "-Wno-override-module"]


def marked_lines(test):
    return {
        (str(path), number)
        for path in test.rglob("*.trl")
        for number, line in enumerate(path.read_text(errors="replace").splitlines(), 1)
        if re.search(r"// error: ", line)
    }


def link(llvm, runtime, program, objects=()):
    """The command ./trellis links with: the runtime's bitcode is optimized with the program."""
    return [*CLANG, "-Xclang", "-mlink-bitcode-file", "-Xclang", runtime, llvm, *objects, "-o", program,
            "-lm", "-lpthread"]


def keep_calls(llvm):
    """The IR with no loop made of the calls in functions that have a musttail call."""
    def marked(found):
        text = found[0]
        if "musttail " not in text:
            return text
        head, rest = text.split("\n", 1)
        return head[: -len("{")] + '"disable-tail-calls"="true" {\n' + rest

    return re.sub(r"(?ms)^define internal tailcc .*?^\}", marked, llvm)


def run_test(test, runtime, scratch):
    """None if the test passes, or what went wrong."""
    name = f"{test.parent.name}-{test.name}"
    llvm = scratch / f"{name}.ll"
    compiled = subprocess.run(
        [COMPILER, "native", LIBRARY, test, llvm], capture_output=True, text=True, timeout=60
    )
    # Trellis has no way to write to standard error, so compile errors are on standard output
    errors = compiled.stdout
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
    # lines of IR a test asks for, where running it cannot tell
    wanted = test / "ir.txt"
    if wanted.exists():
        written = llvm.read_text()
        for line in wanted.read_text().splitlines():
            if line not in written:
                return f"the IR lacks {line!r}"
    # which of its lists the program is said to keep flat
    lists = test / "lists.txt"
    if lists.exists():
        said = subprocess.run(
            [COMPILER, "lists", LIBRARY, test], capture_output=True, timeout=60
        )
        if said.returncode or said.stdout != lists.read_bytes():
            return f"listed {said.stdout.decode(errors='replace')[:500]!r}"
    program = scratch / name
    # a test's C files are compiled first, as ./trellis does
    objects = []
    for source in sorted(test.glob("*.c")):
        objects.append(scratch / f"{name}-{source.stem}.o")
        made = subprocess.run([*CLANG, "-c", source, "-o", objects[-1]], capture_output=True, text=True)
        if made.returncode:
            return "clang failed: " + made.stderr.strip()[:2000]
    built = subprocess.run(link(llvm, runtime, program, objects), capture_output=True, text=True)
    # as ./trellis does (issue 231)
    if built.returncode and "failed to perform tail call elimination" in built.stderr:
        kept = scratch / f"{name}.kept.ll"
        kept.write_text(keep_calls(llvm.read_text()))
        built = subprocess.run(link(kept, runtime, program, objects), capture_output=True, text=True)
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
    # where there are tasks, the program has to behave the same however many
    # threads take them
    tasks = any("standard/task" in path.read_text() or "standard/race" in path.read_text() for path in test.rglob("*.trl"))
    for threads in ("0", "1", "3") if tasks else ("",):
        env = {**os.environ, "TRELLIS_CHECK_MEMORY": "1", **({"TRELLIS_THREADS": threads} if threads else {})}
        try:
            ran = subprocess.run([program, *arguments], cwd=folder, capture_output=True, timeout=30, env=env)
        except subprocess.TimeoutExpired:
            return "timed out"
        if ran.returncode != status:
            return f"status {ran.returncode}, not {status}: {ran.stderr.decode(errors='replace')[:500]}"
        if b"leaked " in ran.stderr:
            return ran.stderr.decode(errors="replace").strip()
        if ran.stdout != expected.read_bytes():
            return f"printed {ran.stdout.decode(errors='replace')[:500]!r}"
    return None


def rebuilds_itself(runtime, scratch):
    """Does the compiler, compiled by itself, give the same IR again?"""
    first, second, again = scratch / "first.ll", scratch / "second.ll", scratch / "trellisc"
    subprocess.run([COMPILER, "build", LIBRARY, ROOT / "compiler", first], check=True)
    subprocess.run([*CLANG, runtime, first, "-o", again, "-lm", "-lpthread"], check=True)
    subprocess.run([again, "build", LIBRARY, ROOT / "compiler", second], check=True)
    return first.read_bytes() == second.read_bytes()


def main():
    wanted = sys.argv[1:]
    subprocess.run([ROOT / "trellis", "--build"], check=True)
    tests = [
        test
        for test in sorted(FEATURES.glob("*/*"))
        if not wanted or any(w in f"{test.parent.name}/{test.name}" for w in wanted)
    ]
    with tempfile.TemporaryDirectory() as folder:
        scratch = Path(folder)
        runtime = scratch / "runtime.bc"
        subprocess.run([*CLANG, "-DTRELLIS_CHECK_RELEASED", "-c", "-emit-llvm", RUNTIME, "-o", runtime], check=True)
        plain = scratch / "plain.bc"
        subprocess.run([*CLANG, "-c", "-emit-llvm", RUNTIME, "-o", plain], check=True)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            results = list(pool.map(lambda test: run_test(test, runtime, scratch), tests))
        fixed = bool(wanted) or rebuilds_itself(plain, scratch)
    failures = [(test, result) for test, result in zip(tests, results) if result]
    for test, result in failures:
        print(f"{test.parent.name}/{test.name}: {result}")
    print(f"{len(tests) - len(failures)} of {len(tests)} tests passed")
    if not fixed:
        print("the compiler does not rebuild itself identically")
    return 1 if failures or not tests or not fixed else 0


if __name__ == "__main__":
    sys.exit(main())
