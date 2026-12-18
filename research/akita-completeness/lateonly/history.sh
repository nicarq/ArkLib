#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/../reference/stage.py" >stage.log
diff -u "$here/../reference/stage.log" stage.log
sed '/^int main() {/,$d' "$here/../earlyspan/physical.cpp" >rows.hpp
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o physical
while read -r k h order; do
    python3 -B "$here/orders.py" "$k" "$h" "$order" >input
    echo "Root rank parameter $k, multiplicity $h, panel order $order"
    nice -n 14 ./physical <input
done <<'CASES'
1003 1 01234567635014423675
1003 2 01234567635014236475
1003 3 01234567635015234567
1003 4 01234567457015234567
1004 2 01234567635014236475
1024 4 01234567457015234567
CASES
