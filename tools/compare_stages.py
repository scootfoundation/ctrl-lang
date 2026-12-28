#!/usr/bin/env python3
"""Build the compiler written in ctrl and compare it with the Python stage.

Three checks:
  - the syntax trees, or the errors, for every .ctrl file and damaged copies;
  - the LLVM IR, or the error, for every test program, the compiler itself and
    damaged copies of the test programs;
  - the compiler built by the ctrl compiler gives the same IR for itself again.

Usage: python3 tools/compare_stages.py [damaged copies per file or program]
"""
import concurrent.futures
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from dump_ast import ROOT_DIR, show


def damaged(source, count, choose):
    """Copies of the source with a piece removed, repeated or replaced."""
    pieces = ['"', "{", "}", "(", ")", "[", "]", ",", ";", ":", "=>", "|>", "..", "x", "X", "1", "1.5",
              "\\", "match", "then", "_", "-", "<", ">", "uses", "pause", "resume", "\n", " ", "@"]
    for _ in range(count):
        start = choose.randrange(len(source) + 1)
        end = min(len(source), start + choose.randrange(0, 6))
        yield source[:start] + choose.choice(["", choose.choice(pieces), source[start:end] * 2]) + source[end:]


def compiled(command, folder, output, on_stdout):
    """The IR for the program in `folder`, or the compile error."""
    ran = subprocess.run([*command(folder, output)], capture_output=True, text=True, timeout=300)
    if ran.returncode == 0:
        return 0, output.read_text()
    return ran.returncode, (ran.stdout if on_stdout else ran.stderr).strip()


def both(program, folder, scratch):
    python = lambda source, output: ["python3", ROOT_DIR / "bootstrap/ctrlc.py", source, "-o", output]
    ctrl = lambda source, output: [program, "build", ROOT_DIR / "library", source, output]
    stem = scratch / f"ir-{abs(hash(str(folder)))}"
    expected = compiled(python, folder, stem.with_suffix(".py.ll"), False)
    got = compiled(ctrl, folder, stem.with_suffix(".ctrl.ll"), True)
    return folder, expected, got


def compare_programs(program, per_program, scratch, choose):
    """The number of programs on which the two compilers differ."""
    tests = sorted(path.parent for path in (ROOT_DIR / "tests/features").rglob("main.ctrl"))
    folders = [*tests, ROOT_DIR / "compiler"]
    for number, test in enumerate(tests):
        files = sorted(test.rglob("*.ctrl"))
        for index in range(per_program):
            copy = scratch / f"program-{number}-{index}"
            shutil.copytree(test, copy)
            changed = copy / choose.choice(files).relative_to(test)
            text = changed.read_text(errors="replace")
            changed.write_text(next(damaged(text, 1, choose)))
            folders.append(copy)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda folder: both(program, folder, scratch), folders))
    different = [(folder, expected, got) for folder, expected, got in results if expected != got]
    for folder, expected, got in different[:5]:
        lines = list(zip(got[1].splitlines(), expected[1].splitlines()))
        at = next((i for i, (a, b) in enumerate(lines) if a != b), 0)
        print(f"{folder}: status {got[0]} and {expected[0]}\n  ctrl:   {lines[at:at + 1]}\n  ctrl:   {got[1][:200]}\n  python: {expected[1][:200]}")
    print(f"{len(folders)} programs, {len(different)} differences")
    return len(different)


def fixed_point(program, scratch):
    """Does the compiler built by the ctrl compiler give the same IR again?"""
    library, source = ROOT_DIR / "library", ROOT_DIR / "compiler"
    first, second, again = scratch / "first.ll", scratch / "second.ll", scratch / "ctrlc2"
    subprocess.run([program, "build", library, source, first], check=True)
    subprocess.run(["clang", "-O1", "-Wno-override-module", first, ROOT_DIR / "runtime/ctrl_runtime.c",
                    "-o", again, "-lm", "-lpthread"], check=True)
    subprocess.run([again, "build", library, source, second], check=True)
    same = first.read_text() == second.read_text()
    print("the compiler rebuilds itself " + ("identically" if same else "DIFFERENTLY"))
    return 0 if same else 1


def main():
    per_file = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    sources = sorted(
        path for folder in ("tests/features", "library", "compiler") for path in (ROOT_DIR / folder).rglob("*.ctrl")
    )
    choose = random.Random(1)
    with tempfile.TemporaryDirectory() as folder:
        scratch = Path(folder)
        program = scratch / "ctrlc"
        subprocess.run([ROOT_DIR / "ctrl", ROOT_DIR / "compiler", program], check=True)
        paths = [str(path) for path in sources if "\ufffd" not in path.read_text(errors="replace")]
        for number, path in enumerate(sources):
            # The big files are slow to damage many times over.
            count = per_file if path.stat().st_size < 4000 else 2
            for index, text in enumerate(damaged(path.read_text(errors="replace"), count, choose)):
                copy = scratch / f"{number}-{index}.ctrl"
                copy.write_text(text)
                paths.append(str(copy))
        differences = 0
        for start in range(0, len(paths), 100):
            batch = paths[start : start + 100]
            ran = subprocess.run([program, "parse", *batch], capture_output=True, text=True, timeout=600)
            if ran.returncode:
                print(f"the ctrl stage stopped with status {ran.returncode}: {ran.stderr[:500]}")
                return 1
            found = ran.stdout
            for index, path in enumerate(batch):
                after = found.index(f"=== {path}\n") + len(path) + 5
                following = found.find(f"\n=== {batch[index + 1]}\n", after) if index + 1 < len(batch) else len(found) - 1
                got = found[after:following]
                expected = show(path)
                if got != expected:
                    differences += 1
                    if differences <= 5:
                        at = next((i for i, (a, b) in enumerate(zip(got, expected)) if a != b), min(len(got), len(expected)))
                        print(f"{path}\n  ctrl:   {got[max(0, at - 80): at + 80]}\n  python: {expected[max(0, at - 80): at + 80]}")
        print(f"{len(paths)} files, {differences} differences")
        differences += compare_programs(program, per_file, scratch, choose)
        differences += fixed_point(program, scratch)
    return 1 if differences else 0


if __name__ == "__main__":
    sys.exit(main())
