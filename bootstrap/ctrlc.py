#!/usr/bin/env python3
"""The bootstrap compiler: ctrl source to LLVM IR.

Usage: python3 bootstrap/ctrlc.py <source folder> -o <program.ll>
"""
import argparse
import sys
from pathlib import Path

from check import check
from errors import CompileError
from lower import lower
from modules import load


def compile_program(source):
    """The LLVM IR for the program whose `main.ctrl` is in `source`."""
    return lower(check(load(source)))


def main():
    arguments = argparse.ArgumentParser(description="Compile a ctrl program to LLVM IR.")
    arguments.add_argument("source", help="the folder holding main.ctrl")
    arguments.add_argument("-o", "--output", required=True, help="the .ll file to write")
    options = arguments.parse_args()
    sys.setrecursionlimit(20000)
    try:
        Path(options.output).write_text(compile_program(options.source))
    except CompileError as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
