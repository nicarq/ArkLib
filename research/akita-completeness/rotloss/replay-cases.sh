#!/bin/bash
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
previous="$here/../characters"
test "$(shasum -a 256 "$previous/replay-cases.sh" | cut -d' ' -f1)" = 587a22c6b075886c631081fd7e1d62d88cfded949ca584dd37f280fc02afccbb
{
    sed -e 's/^here=.*/here=$1/' -e 's|"$root/score/repeated.cpp"|"$2/period.cpp"|' "$previous/replay-cases.sh"
    cat <<'RUN'
nice -n 14 python3 -B "$2/cases.py" >rotation.log
diff -u "$2/cases.log" rotation.log
cat rotation.log
echo "Matched seven traces, three pairs of response ranks and two repeated-row tests."
RUN
} | bash -s -- "$previous" "$here"
