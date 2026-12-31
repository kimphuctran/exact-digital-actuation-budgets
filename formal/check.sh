#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shopt -s nullglob
files=(*.lean)
test "${#files[@]}" -gt 0
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b' "${files[@]}"; then exit 1; fi
lake env bash -euo pipefail -c '
  result=0
  for f in *.lean; do
    echo "Checking $f"
    lean "$f" 2>&1 | tee "$f.log" || result=1
    grep -q "sorryAx" "$f.log" && result=1
    grep -q "axioms" "$f.log" || result=1
  done
  exit "$result"
'
python3 audit.py
