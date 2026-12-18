#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/../reference/stage.py" >stage.log
diff -u "$here/../reference/stage.log" stage.log
python3 -B "$here/stage.py"
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o check
for name in cluster paired overlap circuits; do
    cp "$name.root" root
    nice -n 14 ./check "$name"
done
