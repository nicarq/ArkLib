#!/bin/zsh
# Usage: run-matrix.sh <akita worktree> <log dir>. Runs the release example for every case.
cd "$1" || exit 2
L="$2"
runit(){ name=$1; shift; (env "$@" RUST_MIN_STACK=268435456 /usr/bin/time -l ./target/release/examples/fprime_e2e > $L/$name.log 2>&1; echo "exit_code=$?" >> $L/$name.log); echo "$name $(grep exit_code $L/$name.log) accepted_bad=$(grep -c 'rejected=false' $L/$name.log) $(grep -h 'root_phases_run\|^input=\|verified\|offset_sites\|omission_cases\|^Error' $L/$name.log | tr '\n' ' ')"; }
runit e2e-random-seed1 FPRIME_INPUT=random FPRIME_SEED=1
runit e2e-random-seed2 FPRIME_INPUT=random FPRIME_SEED=2
runit e2e-zero FPRIME_INPUT=zero FPRIME_SEED=1
runit e2e-dig64 FPRIME_INPUT=dig64 FPRIME_SEED=1
runit zeroed-random-seed1 FPRIME_INPUT=random FPRIME_SEED=1 FPRIME_INNER=zeroed
runit zeroed-random-seed2 FPRIME_INPUT=random FPRIME_SEED=2 FPRIME_INNER=zeroed
runit zeroed-zero FPRIME_INPUT=zero FPRIME_SEED=1 FPRIME_INNER=zeroed
runit zeroed-dig64 FPRIME_INPUT=dig64 FPRIME_SEED=1 FPRIME_INNER=zeroed
runit restart-L3x2-random FPRIME_INPUT=random FPRIME_SEED=1 FPRIME_FORCE_EXHAUST=3:2
runit restart-L1x3-zero FPRIME_INPUT=zero FPRIME_SEED=1 FPRIME_FORCE_EXHAUST=1:3
runit restart-L0x1-random FPRIME_INPUT=random FPRIME_SEED=2 FPRIME_FORCE_EXHAUST=0:1
runit restart-Tx1-dig64 FPRIME_INPUT=dig64 FPRIME_SEED=1 FPRIME_FORCE_EXHAUST=6:1
runit restart-pool-L2x2-random FPRIME_INPUT=random FPRIME_SEED=1 FPRIME_FORCE_POOL_FAILURE=2:2
runit restart-pool-L0x1-dig64 FPRIME_INPUT=dig64 FPRIME_SEED=1 FPRIME_FORCE_POOL_FAILURE=0:1
runit restart-abort-L1x256-zero FPRIME_INPUT=zero FPRIME_SEED=1 FPRIME_FORCE_EXHAUST=1:256
