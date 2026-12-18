#!/bin/bash
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
previous="$here/../characters"
test "$(shasum -a 256 "$previous/replay-cases.sh" | cut -d' ' -f1)" = 587a22c6b075886c631081fd7e1d62d88cfded949ca584dd37f280fc02afccbb
{
    sed 's/^here=.*/here=$1/' "$previous/replay-cases.sh"
    cat <<'RUN'
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$2/correlation.cpp" -o correlation
nice -n 14 python3 -B "$2/cases.py" >correlation.log
diff -u "$2/cases.log" correlation.log
cat correlation.log
echo "Reconstructed seven front scores and checked 3584 full trace inequalities."
RUN
} | bash -s -- "$previous" "$here"
