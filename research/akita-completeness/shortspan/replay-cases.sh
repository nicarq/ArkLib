#!/bin/bash
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
previous="$here/../characters"
test "$(shasum -a 256 "$previous/replay-cases.sh" | cut -d' ' -f1)" = 587a22c6b075886c631081fd7e1d62d88cfded949ca584dd37f280fc02afccbb
{
    sed 's/^here=.*/here=$1/' "$previous/replay-cases.sh"
    cat <<'RUN'
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$2/pairs.cpp" -o pairs
for sample in constant alternating field separate repeat two rank56; do
    nice -n 14 ./pairs "$sample.source" >"$sample.pairs"
done
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$root/columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$root/slices/hits.py" >hits.log
diff -u "$root/slices/hits.log" hits.log
nice -n 14 python3 -B "$2/cases.py" >cases.log
diff -u "$2/cases.log" cases.log
cat cases.log
echo "Matched 3584 row pairs and four retained image budgets."
RUN
} | bash -s -- "$previous" "$here"
