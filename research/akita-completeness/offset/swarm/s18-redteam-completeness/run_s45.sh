#!/bin/sh
# Stage adversary L4 -> L5, started after run_final.sh ends. 12 threads.
set -u
while pgrep -f run_final.sh > /dev/null; do sleep 10; done
run() { name=$1; shift; ./s45 "$@" > logs/$name.log 2>&1; echo "$name: ./s45 $* -> exit $?"; }
run s45_pos4_16 pos4:16 600000 1201 12
run s45_pos_64  pos:64  300000 1202 12
run s45_tone0   tone:0  300000 1203 12
