#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/../reference/stage.py" >stage.log
diff -u "$here/../reference/stage.log" stage.log
python3 -B "$here/stage.py"
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o check
for missing in 0 8 21; do
    cp "root$missing" root
    nice -n 14 ./check "$missing"
done
