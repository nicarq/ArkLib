#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ref="$here/../reference"
python3 -B "$ref/stage.py" >stage.log
diff -u "$ref/stage.log" stage.log
python3 -B "$here/fixture.py"
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/lift.cpp" -o lift
nice -n 14 ./lift
