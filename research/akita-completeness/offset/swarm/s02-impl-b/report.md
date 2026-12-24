Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

Largest verified prefix of F′ delivered; the inner offsets of variant Q are NOT implemented. `report.md` could not be written: the Write tool refused a report file for a subagent ("return findings as text"), and I did not work around it. The full report text is below the short list; please save it as `offset/swarm/s02-impl-b/report.md`. The patch and logs are in place:
- `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s02-impl-b/fprime.patch` (46 files, +1603 −158; applies cleanly to 999b59f0)
- `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s02-impl-b/logs/` (19 logs)
- code worktree: `/tmp/akita-swarm/s02-impl-b`

**Issues, one line each**
1. [run] completeness-final.md:619 "F′ adds no bytes by count" is false per input: all-zero input 68,507 → 70,730 bytes (+2,223); random and dig64 move by −28 to +31; all stay under 73,231.
2. [read] Lemma 1.2 (N_d) does not hold for d kept inside the sponge object: Jolt's `grind` clones the sponge and absorbs every proof-of-work candidate (`jolt-transcript/src/prover.rs:147-155`), so each candidate costs one H_dig query on a discarded copy. Live d is unaffected, but the query count exceeds N_d. Needs a lazy digest (not implemented) or a restated count and ε_coll.
3. [read] P1 "restore Σ_0" is not implementable on spongefish 0.8.0 (`ProverState` is not Clone, argument string cannot be truncated). Implemented as detached root phases that recompute Y_0; restarted proofs verify [run]. Lemma 1.2's per-phase counts need restating for this form.
4. [read] (125′) does not say which linear terms are shifted. I shift the reduced relation + compression weight only; trace, binding and virtual terms are unshifted. Honest proofs pass [run]; the proof text should name the terms.
5. [read] R4/R10 give no byte format for the profile binding. I appended 84 bytes to the instance descriptor.
6. [read] E0 windows are per level for C1 only; I derived a schedule rule that reproduces the E1 table on the 30-variable row [exact].
7. [read] Z_q sampler defined for 32-bit q only.
8. [read] Brief says inner offsets "from w^(3) on"; E1 also has them at L0 and L1.
9. [read] Verifier needs spongefish `yolocrypto` to read d; Jolt's `FieldTranscript` is sealed, so the challenge draw is reimplemented.
10. [run] `cargo clippy ... -D warnings` exits 101 on 4 `needless_borrow` lints in `witness_build/finalize.rs`, a file the patch does not touch; with that lint allowed it exits 0.

**Done-when results**
- (a) [run] workspace builds, exit 0.
- (b) [run] `cargo test --offline --workspace --no-fail-fast`: 2,121 passed, 0 failed, 19 ignored. Five pinned-answer tests had to change for version 9: akita-transcript `tags_are_the_padded_protocol_names`, `transcript_has_a_known_answer`, `commitment_digest_has_a_known_answer`; akita-sumcheck `arithmetic_cutover_preserves_proof_and_challenges`; akita-types `committed_group_tests::commitment_digest_has_a_known_answer`.
- (c) [run] 30-variable fp32 dense, release, implemented prefix only: random seeds 1 and 2, all-zero, and `dig64` all verify.
- (d) [run] 61/61 byte flips rejected; 12/12 flips in the L4/L5 norm messages rejected; verifier with k = 0 at the leaf rejects the honest proof, and so does a verifier without ũ in the relation term.
- (e) [run] bytes, unedited v8 vs F′ prefix v9: random s1 70,788 / 70,760; random s2 70,757 / 70,759; zero 68,507 / 70,730; dig64 70,715 / 70,746.
- P_256 [run]: forced exhaustion at L3 for 2 phases gives 3 phases and a verifying proof; at T for 1 phase gives 2 phases and a verifying proof; at L1 for 256 phases the prover aborts with no output.

**Missing**
- All inner offsets: u_t, u_F1, u_F2 (key F_{h−1}) and u_e, u_H1, u_H2 (key E_h); rows (100′) to (106′), (47′); α-evaluation changes; Y_r(α) residual; E_h key capture. The capped Z_q sampler exists and is unit-tested but has no call site.
- P_256 restarts only on stage exhaustion; zero tensor factor and field pool failure still abort.
- C1 cap applied only to the 30-variable row of `fp32_dense.aks`; planner and MSIS audit not rerun.
- Known answers under `transcript-blake2b` and `keccak256-digests` are stale, not built.

**Not checked**
- Any soundness property beyond the listed tamper cases; abort rates (every run was admitted in phase 0); non-CPU backends; chunked or multi-group Euclidean folds; rejection path of (84′) on the direct route; timing. I did not read the other arm's directories.

---

# s02-impl-b: variant F′ in real code (arm B) — full report text

**Status: ISSUES.** A verified prefix of F′ is implemented and runs end to end at 30 variables. The inner offsets of variant Q are not implemented. Section 3 lists exactly what is missing.

- Base commit of the research worktree: efbd142fd (branch akita-offset-completeness).
- Akita revision: 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, own worktree `/tmp/akita-swarm/s02-impl-b` (detached, unpatched HEAD).
- Diff: `fprime.patch` (46 files, +1603 −158, sha256 `1c4d08c8d671911c3df4614e1bc4ab9e2b7c314ab82f22543761440931263141`). It applies cleanly to 999b59f0 [run: `git apply --check`, exit 0].
- Logs: `logs/`.
- Labels: [run] executed here, [read] read in source or document, [exact] computed by a script here, [argued], [guess].

## 0. Possible errors and gaps in the two documents

1. **completeness-final.md line 619, "F′ adds no bytes by count", is false per input.** [run] The all-zero input grows from 68,507 bytes (unedited) to 70,730 bytes (F′ prefix), +2,223. Random and `dig64` inputs move by −28 to +31 bytes. Every measured proof stays below the planner's 73,231. Cause [guess]: with offsets the committed fold digits of an all-zero witness are no longer zero, so later messages and the terminal Rice payload lose their all-zero encoding. Proposed text: "F′ changes no message length bound. Measured proofs on structured inputs can grow up to the size of a generic proof (all-zero input: 68,507 → 70,730 bytes)."
2. **completeness-final.md Lemma 1.2 (N_d) does not match the natural realization of E0.** [read] E0 keeps d "next to its sponge". Jolt's `grind` searches with `pow.search(self.verifier_message_oracle())` (`jolt-transcript/src/prover.rs:147-155`), which clones the sponge and absorbs every candidate. With d inside the sponge object (what I implemented, `offset.rs`, `SideDigestSponge::absorb`), every candidate costs one H_dig evaluation on a discarded copy. The live d is unchanged, so E0 holds, but the prover's H_dig query count is no longer bounded by N_d = 50,721,536, and Lemma 1.1 counts queries. Either E0 must say "the digest step is skipped on proof-of-work search copies" (needs a lazy digest; not implemented), or Lemma 1.2 must add the candidates (up to 2^(g+7) per search, 6,419,200 searches). I did not recompute ε_coll.
3. **P1 of P_256 ("restore Σ_0") cannot be implemented as written on spongefish 0.8.0.** [read] `ProverState` is deliberately not `Clone` and its argument string cannot be truncated (`spongefish-0.8.0/src/narg_prover.rs:59-65`). I implemented the output-equivalent form: each root phase runs on a detached channel copied from the state after the instance binding, and only a completed phase is written to the live channel (`RootPhase`, the same mechanism as `FoldWork::commit`). Y_0 is recomputed in each phase instead of saved. The messages are deterministic, so the output is the same [argued]; restarted proofs verify [run]. Lemma 1.2's "E_0's offsets are derived once in Y_0" and the per-phase absorb counts would need restating.
4. **(125′) does not say which linear terms the shift covers.** [read] In the code the Stage-2 linear weight is three objects: the dense reduced relation weight plus compression weight, the evaluation-trace term, and the norm binding term. I shift the first only. The honest prover passes [run], so the unshifted terms sum to the same value on the cube in these runs. Off the cube the two readings are different polynomials. Proposed text for E4: "m_τ1 here is the relation weight of rows (104″), (103″) and the compression rows; the opening-claim weight and P_bind multiply w̃ unshifted."
5. **R4 and R10 give no byte format for binding the profile.** [read] I appended 84 bytes to the instance descriptor (the two tags, chunk size 4096, word cap 8, N = 256, λ_FS = 50, log2 Q_max = 64). The caps and per-level digit shapes are already in the schedule the descriptor digests [read, `transcript_binding.rs` doc comment]. The 4,096 attempts per fold are bound through the existing nonce width, not restated.
6. **The window table of E0 is indexed by level, for C1 only.** [read] Rule used: response offsets iff the fold is `ReducedEvaluation` with one witness chunk; window = the low min(⌊8/log b⌋, δ_f) balanced digits. [exact] On the 30-variable row this gives none at L0 and L1, [−136,119] at L2, [−16,15] at L3, [−32,31] at L4 and L5, with response lengths 131,072 / 65,536 / 32,768 / 16,384, equal to the E1 table.
7. **The Z_q sampler of E0 is defined for 32-bit words only.** [read]
8. **Kickoff brief against E1.** [read] The brief says inner offsets "from w^(3) on". E1 also places inner offsets at L0 (E_0) and L1 (T_1, E_1). Not resolved, because no inner offset is implemented.
9. **E0 and spongefish.** [read] A verifier can read the sponge state only with the spongefish feature `yolocrypto`, which the verifier build now enables. Jolt's `FieldTranscript` is sealed to its own sponges, so the challenge draw is reimplemented in `channel.rs` over `ChallengeCodec`.

## 1. What is implemented (all in `fprime.patch`)

Data shapes:
- `SideDigestSponge<H>` (`crates/akita-transcript/src/offset.rs`): the sponge plus d, E0 digest rule. Clone copies d, so `FoldPreview::new` copies it and `FoldWork::commit` installs it with the sponge. Only the accepted counter reaches the live d.
- `OffsetSite { digest, level, object, group }`, `OffsetObject` (1 to 7), `OffsetWindow`: SHAKE256 streams, byte window sampler, capped Z_q sampler (`field_offsets`, unit-tested, no call site).
- `ResponseOffsets` (`crates/akita-types/src/proof/response_offset.rs`): one vector per fold, derived at F_h. It serves the plane-0 witness cells (ũ), the physical response order (õ), the prover's decomposition and the norm limbs (R5).
- `RootPhase` (`proof_stream.rs`) and `ProverGrinding::{in_root_phase, fold_key, stage_exhausted}`.

Verifier (written first):
- `crates/akita-verifier/src/fold/mod.rs`: F_h is read right after `read_fold_response`; offsets are recomputed, never read from the proof (R2).
- `stages/physical_l2_norm.rs`: per-claim bound block_len·B′_a·B′_a′ with B′_0 from the window (63 at base 64); leaf uses z̃_0(r_virt) − õ(r_virt); the direct route under offsets is admitted only below (84′).
- `stages/stage2.rs`: relation and compression weights multiply (w̃(r) − ũ(r)); trace, binding and virtual terms unchanged.
- Feature `offset-negative-controls` (`negative_controls.rs`): a verifier that omits one of the two subtractions (convention k = 0).

Prover:
- `akita-prover/src/protocol/fold_grind.rs`, `backend/plans/mod.rs`, `akita-cpu-backend/src/opaque/fold.rs`: each attempt derives o from the preview's d; admission tests y = z + o for range and z for the Euclidean cap (R8); the digits of y are committed; z is kept for the rows.
- Norm: limb-0 table is digit − o; the sent evaluation is the unshifted one (R7).
- Stage 2: a degree-2 addend −ũ·p (`relation_range_image/response_offset_term.rs`).
- P_256 (`protocol/prove/execution.rs`): root phase n tries L0 nonce n only; later stages try 4,096; on stage exhaustion the phase is dropped and n + 1 starts; at most 256 phases.

Constants: `PROTOCOL_VERSION = 9`, all akita-pcs tags v9, T_DIG and T_OFF as specified. C1: `response_l2_sq_cap` of L5 in the 30-variable row of `artifacts/schedules/fp32_dense.aks` (line 96) changed from 1,457,283,367 to 1,603,011,704.

## 2. Results against the "done when" list

(a) [run] `cargo build -j 6 --offline --workspace`, exit 0.

(b) [run] `cargo test -j 6 --offline --workspace --no-fail-fast`: 2,121 passed, 0 failed, 19 ignored, exit 0 (`logs/test_workspace.log`). Before the last two pins were updated the same command gave 2,119 passed, 2 failed (`logs/test_workspace_run1.log`).

Pinned answers changed because the version and tags changed:
1. akita-transcript `proof_stream::tests::tags_are_the_padded_protocol_names` (and the version assertion)
2. akita-transcript `proof_stream::tests::transcript_has_a_known_answer`
3. akita-transcript `proof_stream::tests::commitment_digest_has_a_known_answer`
4. akita-sumcheck `proof_stream::tests::arithmetic_cutover_preserves_proof_and_challenges`
5. akita-types `proof::commitment::committed_group_tests::commitment_digest_has_a_known_answer`

Edited for signature changes only: akita-verifier `stages/stage2` tests (one new argument), akita-cpu-backend `relation_weights/stage2` tests (one new field), akita-prover `fold_grind::tests::joint_grind_skips_different_group_first_nonces`. `fold_preview_matches_live_prover_and_verifier` gained side-digest assertions. Not regenerated and not run: known answers under `transcript-blake2b` and `keccak256-digests`.

(c) [run] Harness `crates/akita-pcs/examples/fprime_e2e.rs`, 30 variables, release. This is the implemented prefix, not full F′.

| Input | Unedited v8, bytes | F′ prefix v9, bytes | Verified | Root phases |
|---|---|---|---|---|
| random, seed 1 | 70,788 | 70,760 | yes | 1 |
| random, seed 2 | 70,757 | 70,759 | yes | 1 |
| all-zero | 68,507 | 70,730 | yes | 1 |
| `dig64` (offset/runs/inputs.tsv: L0 digits in {0, −64}), seed 1 | 70,715 | 70,746 | yes | 1 |

Offsets were active at four folds (levels 2 to 5) and the shifted norm check ran at levels 4 and 5 [run, temporary diagnostics, removed]. Peak resident memory about 8.6 GB.

(d) [run] In every run above: 61 of 61 single-bit flips across the proof rejected; 12 of 12 flips inside the level-4 and level-5 norm messages rejected; a verifier with k = 0 at the leaf rejects the honest proof; a verifier with no ũ in the relation term rejects it; the specified verifier then accepts again.

(e) The table in (c). Baseline is the same harness built from an unpatched copy of 999b59f0 (`/tmp/akita-swarm/s02-impl-b/.baseline`, published L5 cap).

P_256 [run], test feature `restart-controls`:
- level 3 forced to exhaust in phases 0 and 1: 3 phases, 70,757 bytes, verifies, all tamper checks pass;
- terminal forced to exhaust in phase 0: 2 phases, 70,719 bytes, verifies;
- level 1 forced to exhaust in 256 phases: the prover stops after 256 phases with an error and outputs nothing.

## 3. What is missing

1. All inner offsets of variant Q: u_t, u_F1, u_F2 (key T_h = F_{h−1}) and u_e, u_H1, u_H2 (key E_h) at every level; rows (100′), (101′), (102′), the left sides of (103″) and (104′)/(104″), (105′), (106′), (47′); the α-evaluation changes on the lift route; the Y_r(α) residual on the quotient-free route; capture of the key E_h. Nothing above is evidence for or against them.
2. P_256 restart triggers: only stage exhaustion restarts. A zero tensor factor or a field pool failure still returns an error and aborts. I did not locate those sites.
3. Lazy digest on proof-of-work copies (Section 0, item 2).
4. Other schedules: only the 30-variable row of `fp32_dense.aks` carries the C1 cap. Planner not rerun; MSIS audit of the new cap not run. Loading, proving and verifying with it pass [run].
5. Non-default feature builds (`transcript-blake2b`, `keccak256-digests`): stale pins, not built.
6. Diagnostics: with restarts, `logging-transcript` proof ranges also list dropped phases (24 instead of 12 norm ranges in the terminal-restart run); embedded callers get ranges relative to the phase.

## 4. Not checked

- No soundness claim beyond the tamper cases listed.
- Abort rates: every run was admitted in root phase 0.
- Backends other than the CPU backend. An external backend must honour `ValidatedFoldProbePlan::response_offsets()`.
- Chunked folds and multi-group Euclidean folds (excluded by the profile rule).
- The direct norm route under offsets runs in the small-schedule tests [run]; its bound (84′) is enforced but no test hits the rejection.
- Timing.
- I did not read `/tmp/akita-swarm/s01-impl-a` or `offset/swarm/s01-impl-a`.

## 5. Commands and exit codes (in `/tmp/akita-swarm/s02-impl-b`)

| Command | Exit | Log |
|---|---|---|
| `git -C /tmp/akita-w2/akita worktree add /tmp/akita-swarm/s02-impl-b HEAD` | 0 | |
| `cargo build -j 6 --offline --workspace` | 0 | |
| `cargo test -j 6 --offline --workspace --no-fail-fast` | 0 | `test_workspace.log` |
| `cargo clippy -j 6 --offline --workspace --all-targets --keep-going -- -D warnings` | 101 | `clippy.log` (4 `needless_borrow` errors in untouched `witness_build/finalize.rs`) |
| same with `-A clippy::needless_borrow` | 0 | `clippy_allow_needless_borrow.log` |
| `cargo check -j 6 --offline -p akita-verifier --no-default-features --features transcript-keccak` | 0 | `check_verifier_only.log` |
| `cargo build -j 6 --offline --release -p akita-pcs --example fprime_e2e --features logging-transcript,offset-negative-controls,restart-controls` | 0 | `build_fprime_release.log` |
| `FPRIME_INPUT=random FPRIME_SEED=1 RUST_MIN_STACK=268435456 ./target/release/examples/fprime_e2e` | 0 | `fprime_random_seed1.log` |
| same, `FPRIME_SEED=2` | 0 | `fprime_random_seed2.log` |
| same, `FPRIME_INPUT=zero FPRIME_SEED=1` | 0 | `fprime_zero_seed1.log` |
| same, `FPRIME_INPUT=dig64 FPRIME_SEED=1` | 0 | `fprime_dig64_seed1.log` |
| random seed 1 with `FPRIME_FORCE_EXHAUST=3:2` | 0 | `fprime_restart_L3x2.log` |
| dig64 seed 1 with `FPRIME_FORCE_EXHAUST=6:1` | 0 | `fprime_restart_Tx1.log` |
| zero seed 1 with `FPRIME_FORCE_EXHAUST=1:256` | 1 (expected: prover aborts) | `fprime_restart_abort_L1x256.log` |
| baseline: `git archive HEAD \| tar -x -C .baseline`, copy the harness, `cargo build -j 4 --offline --release -p akita-pcs --example fprime_e2e` in `.baseline` | 0 | `build_baseline.log` |
| baseline runs, the four inputs | 0 each | `baseline_*.log` |
| `git apply --check fprime.patch` on a fresh worktree at 999b59f0 (worktree removed afterwards) | 0 | |

`--locked` is not usable: the patch adds the `shake` dependency edge to `akita-transcript`, which changes `Cargo.lock` by one line. All builds used `--offline`.

Side effects to know about: `/tmp/akita-swarm/s02-impl-b` holds `.baseline/` (unpatched copy with its own `target/`) and `target/`; `git add -N` was used on the six new files in my worktree's index so the patch includes them. I briefly added and removed a second worktree `/tmp/akita-swarm/s02-patchcheck` to check the patch applies.
