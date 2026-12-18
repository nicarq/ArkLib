#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/../reference/stage.py" >stage.log
diff -u "$here/../reference/stage.log" stage.log
sed '/^void checkMoves(/,$d' "$here/../localspan/physical.cpp" >field-check.hpp
echo '}' >>field-check.hpp
grep -q '^struct Rows {' field-check.hpp
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o physical
nice -n 17 ./physical
