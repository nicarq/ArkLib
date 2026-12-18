#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ref="$here/../reference"
for name in opposite partial zero independent five; do
    mkdir "$name"
    (
        cd "$name"
        python3 -B "$ref/stage.py" >stage.log
        diff -u "$ref/stage.log" stage.log
        python3 -B "$here/fixture.py" "$name"
        c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/history.cpp" -o history
        nice -n 14 ./history "$name"
    )
done
