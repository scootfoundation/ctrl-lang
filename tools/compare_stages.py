#!/usr/bin/env python3
"""Build the compiler written in ctrl and compare it with the Python stage.

So far the ctrl compiler only parses. This compares the syntax trees, or the
errors, for every .ctrl file in the repository and for damaged copies of them.

Usage: python3 tools/compare_stages.py [damaged copies per file]
"""
import random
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
        paths = [str(path) for path in sources]
        for number, path in enumerate(sources):
            # The big files are slow to damage many times over.
            count = per_file if path.stat().st_size < 4000 else 2
            for index, text in enumerate(damaged(path.read_text(), count, choose)):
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
    return 1 if differences else 0


if __name__ == "__main__":
    sys.exit(main())
