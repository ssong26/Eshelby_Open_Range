#!/usr/bin/env bash
# usage: bash check.sh /path/to/LeanSolid   (already built there: lake exe cache get && lake build LeanSolid)
# LeanSolid commit 004f152d90463b6fc9932b7edadf3b8eefdae588, Lean 4.36.0, Mathlib v4.36.0
# Compiles every file into a new empty folder, JOBS files at a time (default 4).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; out="$(mktemp -d)"
cd "$1"; export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"; bin="$(lake env which lean)"
cd "$here"; "$bin" --version
{ echo "all:"
  for f in base/*.lean *.lean; do
    b="$(basename "$f" .lean)"; d=""
    for i in $(tr -d '\r' < "$f" | sed -nE 's/^import ([A-Za-z0-9]+)$/\1/p'); do
      if [ -f "$i.lean" ] || [ -f "base/$i.lean" ]; then d="$d $out/$i.olean"; fi
    done
    printf 'all: %s\n%s:%s\n\t@"%s" -o $@ %s > %s 2>&1 || { cat %s; exit 1; }\n\t@echo "ok %s"\n' \
      "$out/$b.olean" "$out/$b.olean" "$d" "$bin" "$f" "$out/$b.log" "$out/$b.log" "$f"
  done; } > "$out/Makefile"
make -f "$out/Makefile" -j "${JOBS:-4}" all
echo "files compiled: $(ls "$out"/*.olean | wc -l) of $(ls base/*.lean ./*.lean | wc -l)"
grep "depends on axioms" "$out/Main.log"
if grep -l "declaration uses" "$out"/*.log; then echo "FAIL: incomplete proof"; exit 1; fi
if grep -rnE '\b(sorry|native_decide|axiom|admit)\b' --include=*.lean . | grep -v '#print axioms'; then echo "look at the lines above"; fi
echo "done"
