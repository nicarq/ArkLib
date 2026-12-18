#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/../slices/reconstruct.sh"
nice -n 16 python3 -B "$here/../slices/examples.py" > examples.log
diff -u "$here/../slices/examples.log" examples.log
nice -n 16 python3 -B "$here/inputs.py" > inputs.json
for step in prefix dependence moments obstruction aggregate; do
    nice -n 16 python3 -B "$here/$step.py" > "$step.log"
    diff -u "$here/$step.log" "$step.log"
    cat "$step.log"
done
