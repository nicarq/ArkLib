#!/bin/bash
set -euo pipefail
umask 077
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/../slices/reconstruct.sh"
nice -n 16 python3 -B "$here/../slices/examples.py" > examples.log
diff -u "$here/../slices/examples.log" examples.log
nice -n 16 python3 -B "$here/../exteriorlaw/inputs.py" > inputs.json
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/lags.cpp" -o lags
for name in separate two repeat constant alternating field; do
    nice -n 16 ./lags "$name.source" "$here/../powers/fees.txt" 16 > "$name.pair"
    echo "Recomputed inter-column rotation bounds for $name."
done
