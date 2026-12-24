#!/bin/bash
# Builds the probe in the patched and pristine worktrees, then the event logger in the pristine one.
export CARGO_TARGET_DIR=/tmp/akita-swarm/s14-size-security/target
B=/tmp/akita-swarm/s14-size-security
mkdir -p $B/bin
(cd $B/patched && cargo build --release -j 4 -p akita-planner --example w2_probe --features catalog-security) ; echo "patched_build_exit=$?"
cp $CARGO_TARGET_DIR/release/examples/w2_probe $B/bin/w2_probe_patched
(cd $B/pristine && cargo build --release -j 4 -p akita-planner --example w2_probe --features catalog-security) ; echo "pristine_build_exit=$?"
cp $CARGO_TARGET_DIR/release/examples/w2_probe $B/bin/w2_probe_pristine
(cd $B/pristine && cargo build --release -j 4 -p akita-pcs --example k5_events --features logging-transcript) ; echo "k5_build_exit=$?"
cp $CARGO_TARGET_DIR/release/examples/k5_events $B/bin/k5_events
