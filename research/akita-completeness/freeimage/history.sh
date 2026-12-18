#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root="$here/.."
for size in 180 1024 385 181; do
    mkdir "$size"
    (
        cd "$size"
        python3 -B "$root/reference/stage.py" >stage.log
        diff -u "$root/reference/stage.log" stage.log
        if [[ "$size" == 180 ]]; then
            python3 -B "$here/tagged.py"
        elif [[ "$size" == 385 ]]; then
            python3 -B "$here/separated.py"
        elif [[ "$size" == 181 ]]; then
            python3 -B "$here/copies.py"
        else
            python3 -B "$root/response/fixture.py" separate
        fi
        c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o check
        nice -n 14 ./check "$size"
    )
done
