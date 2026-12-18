#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/../reference/stage.py" >stage.log
diff -u "$here/../reference/stage.log" stage.log
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o check
while read -r n rank twist marker; do
    python3 -B "$here/family.py" "$n" "$rank" "$twist" "$marker" >model.input
    echo "Blocks $n rank $rank changed order $twist shifted column $marker"
    nice -n 14 ./check <model.input
done <<'CASES'
8 1003 0 0
8 1003 1 0
8 1024 0 0
9 1003 0 0
10 1011 0 0
11 1016 0 0
12 1007 0 0
13 1023 0 0
14 1003 0 0
14 1003 0 1
15 1003 1 0
16 1003 1 0
17 1003 1 0
18 1003 1 0
19 1003 1 0
20 1024 0 0
CASES
