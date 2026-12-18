#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/../reference/stage.py" >stage.log
diff -u "$here/../reference/stage.log" stage.log
cp "$here/patterns.txt" .
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o check
nice -n 17 ./check
