#!/bin/sh
# Replace seed/ctrlc.ll with the current compiler, compiled by itself.
set -e
root=$(cd "$(dirname "$0")/.." && pwd)
"$root/ctrl" --build
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$root/build/ctrlc" build "$root/library" "$root/compiler" "$work/next.ll"
clang -O1 -Wno-override-module "$work/next.ll" "$root/runtime/ctrl_runtime.c" -o "$work/next" -lm -lpthread
"$work/next" build "$root/library" "$root/compiler" "$work/again.ll"
if ! cmp -s "$work/next.ll" "$work/again.ll"; then
    echo "the compiler does not rebuild itself identically; seed/ctrlc.ll is unchanged" >&2
    exit 1
fi
cp "$work/next.ll" "$root/seed/ctrlc.ll"
echo "seed/ctrlc.ll updated"
