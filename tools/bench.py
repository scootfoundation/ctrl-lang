#!/usr/bin/env python3
"""Time the compiler and the programs it builds. The programs are in tools/bench/.

Usage: python3 tools/bench.py [name ...]    a name is part of a program's name

Prints the best of three runs: how long the compiler takes on its own source,
and for each program how long it runs and the most memory it holds.
"""
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def measure(command):
    """Seconds and peak MB of the fastest of three runs, and what was printed."""
    best = None
    for _ in range(3):
        with tempfile.TemporaryFile() as out:
            start = time.perf_counter()
            process = subprocess.Popen(command, stdout=out, cwd=ROOT)
            _, status, usage = os.wait4(process.pid, 0)
            seconds = time.perf_counter() - start
            process.returncode = os.waitstatus_to_exitcode(status)
            out.seek(0)
            printed = out.read().decode().strip()
        if process.returncode:
            sys.exit(f"{command[0]} failed: {printed}")
        if best is None or seconds < best[0]:
            best = (seconds, usage.ru_maxrss / 1024, printed)
    return best


def main():
    wanted = sys.argv[1:]
    subprocess.run([ROOT / "trellis", "--build"], check=True)
    with tempfile.TemporaryDirectory() as folder:
        scratch = Path(folder)
        if not wanted or any(w in "compiler" for w in wanted):
            command = [ROOT / "build/trellisc", "build", ROOT / "library", ROOT / "compiler", scratch / "c.ll"]
            seconds, memory, _ = measure(command)
            print(f"{'compiler':10} {seconds:7.2f} s {memory:7.0f} MB")
        for source in sorted((ROOT / "tools/bench").iterdir()):
            if wanted and not any(w in source.name for w in wanted):
                continue
            program = scratch / source.name
            subprocess.run([ROOT / "trellis", source, program], check=True)
            seconds, memory, printed = measure([program])
            print(f"{source.name:10} {seconds:7.2f} s {memory:7.0f} MB   {printed}")


if __name__ == "__main__":
    main()
