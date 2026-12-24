Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

The root restart works with no verifier change, but P_256 cannot be implemented exactly as completeness-final.md Section 2.4 writes it. None of the mismatches breaks Theorem 3.10 or 8.1.

**report.md was not written**: the harness refused the file write for a subagent. The patch and logs are in the swarm folder; this hand-back is the report. Please save it as `offset/swarm/s04-restart-policy/report.md` if you need the file.

- Base commit efbd142fd. Akita 999b59f0, unpatched worktree `/tmp/akita-swarm/s04-restart-policy`.
- Patch: `offset/swarm/s04-restart-policy/restart-policy.patch` (13 files, +905 −90, sha256 f6567c99…4114). Logs: `offset/swarm/s04-restart-policy/logs/`.
- Runs used the published `fp32_dense` rows at 20 and 30 variables, release builds, arm64, rustc 1.99.1.

## Possible errors in the proof documents

1. **P1 lists too little state to restart the code's prover.** [read] After Σ_0 the prover consumes private state that no API can copy:
   - commitment material, moved into `begin_recursive_witness` (`ring_relation.rs:231-241`);
   - the witness handle, moved into `commit_witness` (`prove/fold/mod.rs:546`) and on through the levels (`execution.rs:166, 200`);
   - prepared opening and accepted fold handles, which have no `Clone` bound (`backend/traits.rs:24-29`);
   - the backend session (`execution.rs:95`).
   
   What is implementable: rewind the channel to its entry state, rerun Y_0, and check that fold 0 is reached in the saved Σ_0. That check passed in every restarted phase. [run]
2. **"Compute everything before fold 0's first attempt once" is false for an implementation.** Y_0 is recomputed in every phase. Lemma 1.2 already counts it that way, so no bound changes. The restart relies on Y_0 being deterministic, which the documents do not state; it holds for the CPU backend. [run]
3. **The transcript library forbids the restore P1 describes.** [read] spongefish 0.8.0 `ProverState` is deliberately not `Clone`, and its argument string is private and append-only (`narg_prover.rs:61-64, 82, 86`). A rewind must build a new channel object, which has new private coins. Akita draws none, but a caller of `batched_prove_embedded` that does would lose them on a restart.
4. **The restart event "a tensor factor is zero" has no counterpart in the code.** [read] Neither the prover (`opening_reduction.rs:140-153`) nor the verifier (`extension_claim.rs:442-449`) tests the factor. Theorem 3.10 step (a), line 384, leans on that event. I did not trace whether the verifier accepts θ_g = 0.
5. **"No proof-size penalty" holds for the bound, not the bytes.** [run] At 30 variables the proof is 70,751 bytes unforced, 70,780 after one restart, 70,743 after three. Nonces and counters are LEB128 (`nonce.rs:47-67`), so a kept fold-0 nonce of 128 or more costs 2 bytes instead of 1. The planner prices nonces at their maximum, so the 75,163 bound stands. [read]
6. **2^41.614 is a valid upper bound but 7.8 bits above the plan's own limit.** [exact, from `referee-fixes/k5_plan_dump.log`] It prices every search at 2^19. This reaches soundness-final.md 7.1 and 7.3, which belong to another slice.

   | 256 phases, all later windows exhausted | Proof-of-work probes |
   |---|---:|
   | documents' formula | 2^41.614 |
   | hard maximum from the plan's counter widths | 2^33.848 |
   | expectation | 2^26.848 |

   - Per restart, exhausting one real 4,096-nonce window costs in expectation 2^18.0 probes at L1, 2^16.0 at L2 and 2^15.05 at each of L3 to T.
   - Measured, a complete phase at 30 variables made 498 live searches with 11,057 to 21,712 counters and 7 previews with 234 to 957. [run]
   - The formula omits one or two fingerprint squeezes per attempt (`proof_stream.rs:936, 991`), at most 2^23.6 over a run, which is negligible. [read]
   - Its 1,411,072 term overcounts: the code squeezes one challenge message per group per attempt. [read]

## Other mismatches with the code

- **Fold-0 window.** [read] The unedited prover searches 4,096 nonces at fold 0 like every level and has no restart (`fold_grind.rs:101, 191-204, 447`). P_256 never emits a fold-0 nonce in [256, 4,095], which the verifier would accept.
- **Exhaustion is untyped.** [read] It is the same `InvalidInput` as caller errors, so the restart needs its own flag.
- **Field pool failure is ambiguous.** [read] It shares one error with "unsupported length" (`channel.rs:93-99`). The patch restarts on either.
- **N = 256 is bound nowhere.** [read] The plan digest binds the nonce width and the 4,096 attempts (`transcript_grinding.rs:41-55`) only. "No verifier change" holds because of that; binding P_256 into the schedule digest, as soundness-final.md 7.1 requires, changes the descriptor on both sides.
- **More state to reset than P1 names.** [read] `ProverGrinding.invalid` and `serialized_nonce_bytes` (`replay.rs:292-293`), backend sessions (abort, then prepare and begin again), hand-off state and proof identity. The `logging-transcript` event log keeps the discarded phases' records (not run).
- **K3, K4, K5, P2, P3 and A1 match** as far as the restart exercises them. Σ_0 sat at argument length 256 bytes with the plan cursor at (0, 0) in every phase. [run]

## What ran

| Claim | Evidence |
|---|---|
| Unforced path is byte-identical to the unedited prover | 6 proofs (seeds 0, 1, 2 at 20 and 30 variables) equal those from a binary built on unpatched source, with and without the hook feature [run] |
| Proof after k forced restarts verifies, k = 1, 3 | forced at each level 1 to 5 (20 variables) and 1 to 6 (30 variables): 22 proofs, all verify [run] |
| No verifier change | the same 22 files verify with a verifier built from unpatched 999b59f0, and a one-bit change is rejected [run]; the patch touches no `akita-verifier` file and its `replay.rs` changes are prover-only [read] |
| Proof depends only on the kept root nonce | 4 distinct digests across the 22 files, one per (size, k) [run] |
| 256 exhausted phases abort cleanly | error "fold grind exhausted 256 root phases", then an unforced proof equal to the reference [run, 20 variables] |
| 498 once-only proof-of-work sites, 7 stages | 30 variables [run] |

The exit codes were all 0 for:
- the `restart_policy` test at both sizes, with and without hooks;
- unit tests of the three changed crates (407 passed);
- an integration subset (27 passed, run before a last hook-only edit);
- clippy with `--no-deps` on the changed crates and the test.

Without `--no-deps`, clippy fails in `akita-cpu-backend/.../finalize.rs:738`, which the patch does not touch.

The patched test command is `RUST_MIN_STACK=268435456 RESTART_NUM_VARS={20,30} RESTART_BASELINE_DIR=/tmp/akita-swarm/s04-baseline RESTART_RESTARTED_DIR=/tmp/akita-swarm/s04-restarted cargo test -j 4 --release --locked -p akita-pcs --features restart-test-hooks --test restart_policy -- --nocapture --test-threads=1`.

## Proposed text changes (completeness-final.md)

- **P1:** "Σ_0 is the transcript sponge, the side digest d, the argument string and the plan cursor after Y_0. A root phase starts from Σ_0 with the prover's private state as it was after Y_0. In the code that private state cannot be copied, so an implementation rewinds the channel to its entry state, recomputes Y_0, which is deterministic, and checks that it reaches Σ_0. Either way every message of the failed phase is discarded."
- **Section 2.4, first policy line:** drop "once", and add "An implementation may recompute Y_0 in each phase. Lemma 1.2 counts it that way."
- **Section 2.4, tensor line:** add "The code at 999b59f0 has no zero test on the tensor factor in prover or verifier. This restart event is specification."
- **Line 7 and Section 9:** "P_256 without the offsets was implemented and run on the published fp32 rows at 20 and 30 variables. The unedited verifier accepts its proofs after 1 and 3 forced restarts. F′ is not implemented."
- **Wherever "no proof-size penalty" appears:** say the bound is unchanged and the actual length varies by a few tens of bytes with the kept nonces.

## Not checked

- C1 itself (L5 cap ×1.1) and anything with the offsets of F′.
- A restart from a real rejection: every stage admitted nonce 0 in every run, even with the window capped at 1, so only the forced path ran.
- The field-pool and zero-tensor restart branches, which compiled but never executed.
- Restart inside an embedded transcript, with a setup batch, several backends or several opening groups.
- Wall-clock cost of a restart, the full workspace suite, and the verifier-only configurations.
- The 20-variable baseline run was not logged to a file; its proofs are in `logs/baseline_proofs.sha256`.
