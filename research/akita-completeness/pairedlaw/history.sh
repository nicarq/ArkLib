#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/../reference/stage.py" >stage.log
diff -u "$here/../reference/stage.log" stage.log
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o physical
for k in 0 10 21; do
    for missing in 0 1 2; do
        python3 -B "$here/witness.py" "$k" "$missing" >input
        printf 'Root rank %d. ' "$((1024-k))"
        nice -n 14 ./physical "$missing" <input
    done
done
