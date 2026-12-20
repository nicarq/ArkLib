#!/bin/sh
# Recomputes every log of this directory. maskonly is a sampling experiment.
set -eu
cd "$(dirname "$0")"
python3 -B rows.py > rows.log
python3 -B family.py > family.log
python3 -B average.py > average.log
python3 -B columns.py > columns.log
bin=$(mktemp -d)/maskonly
cc -O2 -o "$bin" maskonly.c -lm
"$bin" 6000 > maskonly.log
