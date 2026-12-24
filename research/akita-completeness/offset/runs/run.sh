#!/bin/sh
# One honest proof of the instrumented real prover, fp32 direct schedule, 30 variables.
# usage: run.sh NAME 'BAD_ROOT spec' [seed] [point]
#   spec '-' keeps the profile's own dense generator. Logs go to $RUNS/NAME.
#   BAD_PROBES (default 1,1,1,4096,4096,4096,4096) sets how many nonces each level probes.
#   BAD_PICK=level:k keeps the k-th admitted nonce at that level (validation runs only).
set -eu
NAME=$1; SPEC=$2; SEED=${3:-0}; POINT=${4:-random}
BIN=${BIN:-/tmp/akita-w6/akita/target/release/examples/profile}
RUNS=${RUNS:-/tmp/akita-w6/runs}
D=$RUNS/$NAME
mkdir -p "$D"
if [ "$SPEC" = "-" ]; then unset BAD_ROOT; else export BAD_ROOT="$SPEC"; fi
if [ -n "${DUMP:-}" ]; then mkdir -p "$D/dump" && export BAD_DUMP="$D/dump"; fi
printf '%s\t%s\t%s\t%s\t%s\n' "$NAME" "$SPEC" "$SEED" "$POINT" "${BAD_PICK:-}" >"$D/input.tsv"
env BAD_PROBES="${BAD_PROBES:-1,1,1,4096,4096,4096,4096}" BAD_POINT="$POINT" REFEREE_SEED="$SEED" \
  AKITA_MODE=dense_fp32 AKITA_NUM_VARS=30 AKITA_PROFILE_TRACE=0 RUST_LOG=info \
  RAYON_NUM_THREADS="${THREADS:-30}" \
  /usr/bin/time -l "$BIN" >"$D/out.raw" 2>"$D/err.log" || echo "$NAME: prover exit $?" >>"$D/err.log"
sed 's/\x1b\[[0-9;]*m//g' "$D/out.raw" \
  | grep -E "response model sample|source moments|proof_bytes|verify (multi|single) threaded OK|ERROR|panick" \
  | sed -E 's/^.*(terminal fold response model sample|fold response model sample|recursive witness source moments|akita batched prove complete|verify multi threaded OK|verify single threaded OK)/\1/' \
  >"$D/out.log"
rm -f "$D/out.raw" "$D"/dump/[lc]57546368.i8
gzip -f "$D/err.log"
grep -c "verify multi threaded OK" "$D/out.log" | sed "s/^/$NAME verified: /"
