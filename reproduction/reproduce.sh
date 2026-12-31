#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export PYTHONOPTIMIZE=0
python3 -m unittest discover -s tests -v
for script in verify verify_precision test_regressions verify_all_boxes verify_bit_caps cross_check refinement
do
  python3 "reproduction/$script.py"
done
if [ "$#" = 0 ]; then
  python3 reproduction/plot.py
elif [ "$1" != "--no-plot" ]; then
  echo 'Usage: sh reproduction/reproduce.sh [--no-plot]' >&2
  exit 2
fi
