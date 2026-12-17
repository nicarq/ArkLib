#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
work=$(mktemp -d .build.XXXXXXXX)
trap 'rm -f "$work/directions"; rmdir "$work"' EXIT
TMPDIR="$PWD/$work" clang++ -std=c++17 -Wall -Wextra -Werror -O3 directions.cpp -o "$work/directions"
"$work/directions"
