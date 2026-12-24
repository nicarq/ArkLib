#!/bin/sh
# usage: batch.sh INPUTS.tsv   (columns: name, spec, seed, point, note). Skips runs already done.
set -u
H=$(cd "$(dirname "$0")" && pwd)
while IFS="$(printf '\t')" read -r name spec seed point note; do
  [ -f "$H/runs/$name/err.log.gz" ] && continue
  sh "$H/run.sh" "$name" "$spec" "$seed" "$point"
done <"$1"
