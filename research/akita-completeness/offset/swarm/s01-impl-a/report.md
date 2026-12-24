Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

Arm A delivers a verified prefix of F′, not all of it: the side digest, the SHAKE256 oracle, PROTOCOL_VERSION 9, and response offsets at L2..L5 with verifier subtraction run end to end at 30 variables. Variant Q inner offsets, P_256, the C1 cap and the schedule-digest binding are not implemented.

**No `report.md` exists.** The Write tool refused it ("Subagents should return findings as text"), and I did not route around the refusal. This message is the full report; save it as `offset/swarm/s01-impl-a/report.md` if you want the file. The patch and logs are in place.

- Research base commit efbd142fd; Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, bare (no planner patch), worktree `/tmp/akita-swarm/s01-impl-a`.
- Patch: `offset/swarm/s01-impl-a/fprime.patch` (`git diff HEAD`, 33 files, +1,424 −70, new files included; reverse-applies cleanly to the worktree).
- Logs: `offset/swarm/s01-impl-a/logs/`.

## Possible errors in the two documents (top items)

1. **"F′ adds 0 proof bytes" is false for emitted proofs.** [run] completeness-final.md line 27 says so. On the all-zero input the unedited proof is 68,505 bytes and the proof with response offsets alone is 70,730 (+2,225) (`baseline_zero.log`, `fprime_zero.log`). No offset is sent, so the statement holds for the wire format and the planner bound only. [guess] The offsets make an all-zero witness non-zero and a variable-length message grows; I did not locate which one. Proposed text: "F′ adds no message and does not change the planner's byte bound. Emitted sizes can differ because some messages have variable length (measured 68,505 to 70,730 bytes on the all-zero input)."
2. **(125′) does not pin m_τ in code terms.** [read] The linear weight on w̃ in `akita-verifier/src/stages/stage2.rs` is the sum of the relation weight, the compression weight, the evaluation-trace row weight, the norm binding, and (L0/L1) the packing weight. I took m_τ := relation weight + compression weight, with trace and binding left on w̃; this verifies on four inputs [run]. Another choice that agrees on the sum gives a different polynomial, so two faithful implementations need not interoperate. Proposed E4 text: "m_τ is the weight of the A, B, D and compression rows after ring switching (`eval_flat_at_point` plus `ReducedCompressionRelationWeights::evaluate_at_point`); the evaluation-trace weight and m_bind multiply w̃."
3. **The response window is given per level, not by rule.** [exact: unit test `windows_are_those_of_e0`; run trace] The rule "range of the low δ_f − 1 balanced digits of the response base" reproduces W_2 = [−136, 119], W_3 = [−16, 15], W_4 = W_5 = [−32, 31]. The documents should state the rule or say the table is normative for this schedule only.

## Implemented [read: the patch]

- **Side digest (E0).** `SideDigest` and `DigestingSponge<S>` in `crates/akita-transcript/src/offset_oracle.rs`; `TranscriptSponge` is now `DigestingSponge<Keccak>`. Absorbs update d, squeezes do not. `FoldPreview::new` copies the sponge and so copies d; `FoldWork::commit` installs the preview's sponge and so installs d; proof-of-work candidates run on clones, so only the accepted counter enters d.
- **Offset oracle.** `OffsetSite`, `OffsetObject`, `ResponseOffsetWindow`: the SHAKE256 stream with 4,096-coordinate chunks, the byte window sampler, and the capped Z_q sampler (8 words, total).
- **Response offsets.** `ResponseOffsetProfile`, `ResponseOffsets`, `ResponseCellPlacement` in `crates/akita-types/src/response_offsets.rs`; `ResponseShiftTerm` in `akita-cpu-backend` for the −m_τ·ū addend of Stage 2.
- **Prover, L2..L5.** o^(h) is keyed at F_h on the preview; the probe admits on y = z + o for the digit bounds and on z for the squared-L2 cap; the witness holds the digits of y.
- **Verifier, L2..L5.** It recomputes o^(h) from its own d; Stage 2 subtracts m_τ(r)·ũ(r); the norm leaf subtracts õ(r_virt) once from limb 0; the per-claim bound is block_len·B′_a·B′_a′ with B′_0 = 63.
- **Version.** PROTOCOL_VERSION 9 and v9 tags. No flag gates any of this.

## Missing (exactly)

1. **Variant Q** (u_t, u_F1, u_F2, u_e, u_H1, u_H2 and the primed rows): not started. The capped Z_q sampler and object tags exist and are unit-tested but nothing calls them, so keys E_h and T_{h+1} are never read.
2. **P_256**: not implemented. The prover still tries up to 4,096 nonces at every level including L0 and errors on exhaustion (`fold_grind.rs`, `first_jointly_accepted_nonce`).
3. **C1 (L5 cap ×1.1)**: not applied. Runs use the checked-in `artifacts/schedules/fp32_dense.aks` with L5 cap 1,457,283,367.
4. **Schedule-digest binding (R4/R10)** of the profile, samplers, P_256 and (50, 2^64): not implemented. Only the version and tags separate this from the unedited protocol.
5. **Direct norm route (84′)**: a level with offsets and the `Direct` shape is refused with InvalidSetup. This schedule has none.

## Checks [run]

**(a) Workspace build.** `cargo build -j 4 --workspace --release` exit 0 (`build_workspace.log`).

**(b) Tests.** `cargo test -j 4 --release --workspace --no-fail-fast`:
- Before I touched any expected value: 2,119 passed, 4 failed, exit 101 (`test_workspace_before_kat_update.log`).
- After updating those four vectors: 2,123 passed, 0 failed, 19 ignored, exit 0 (`test_workspace.log`).

The four tests that must change because of the version are all known-answer vectors:
- akita-transcript `proof_stream::tests::transcript_has_a_known_answer`
- akita-transcript `proof_stream::tests::commitment_digest_has_a_known_answer`
- akita-types `proof::commitment::committed_group_tests::commitment_digest_has_a_known_answer`
- akita-sumcheck `proof_stream::tests::arithmetic_cutover_preserves_proof_and_challenges`

The version and tag assertions in `akita-transcript/src/proof_stream/tests.rs` also changed. I replaced the vectors for the default feature set only; the `transcript-blake2b` and `keccak256-digests` branches still hold v8 values and were not run. Seven new unit tests pass.

**(c) and (e) End to end and sizes.** fp32 dense, 30 variables, release, `RUST_MIN_STACK=268435456 FPRIME_INPUT=<x> ./target/release/examples/fprime_e2e` from the final build. All four exit 0 with `verified=true` (`fprime_<x>.log`; baseline `baseline_<x>.log`, same harness on the unedited revision):

| input | unedited bytes | patched bytes | difference |
|---|---|---|---|
| random | 70,743 | 70,712 | −31 |
| zero | 68,505 | 70,730 | +2,225 |
| dig64 (`runs/inputs.tsv`, dig(64,1)) | 70,783 | 70,751 | −32 |
| ext (`runs/inputs.tsv`, ext(1)) | 70,763 | 70,739 | −24 |

These are sizes of the prefix (no inner offsets, cap not ×1.1), one run per input. The v9 tags alone gave 70,726 on random in an earlier run whose log I did not keep.

**Offset sites.** A temporary trace line (not in the patch) shows the E1 counts (`fprime_stageB_trace_<x>.log`):
- L0, L1: none.
- L2: 131,072 in [−136, 119].
- L3: 65,536 in [−16, 15].
- L4, L5: 32,768 and 16,384 in [−32, 31], with the LimbGram norm shape (block 4,096, 2 limbs).

**(d) Negative controls.** The k = 0 controls used three temporary environment hooks, recorded in `logs/negative_control_temporary.patchdiff` and removed from the patch:
- Verifier with k = 0 at the norm leaf: honest proof rejected with InvalidProof, exit 1. L2 and L3 pass and L4 rejects (`neg_verifier_k0_stage1.log`).
- Verifier omitting the Stage-2 term: rejected, exit 1 (`neg_verifier_k0_stage2.log`).
- Verifier omitting both: rejected, exit 1 (`neg_verifier_k0_all.log`).
- Prover adding no offsets against the unchanged verifier: rejected, exit 1 (`neg_prover_k0.log`).
- Tamper: bit 0 flipped in every 16th byte of the 70,712-byte proof, 4,420 proofs, 0 accepted, exit 0 (`tamper_stride16_random.log`, final binary).

Limbs are not on the wire in clear, so "flip an offset-affected limb" was realised as byte flips over the whole proof plus the k = 0 controls.

## Other findings

4. **The verifier cannot read "d next to the sponge" in spongefish 0.8.0.** [read] The sponge field of `VerifierState` is public only under `yolocrypto`; the patch enables that feature for every build of akita-transcript. The alternative is a wrapper channel that mirrors every absorb. The spec should say where d lives in channel terms.
5. **A wrapper sponge loses jolt's `FieldTranscript`.** [read, run] `UniformBytes` is sealed, so `challenges()` in `proof_stream/channel.rs` is rewritten on the public `ChallengeCodec` calls. The runs and codec tests pass, but it re-implements the K1 draw and needs review against jolt's `draw_challenges`.
6. **Slice text against E1.** [read] "Offsets from w^(3) on" is right for response offsets only; variant Q's inner offsets start at L0 (E_0), so they are already in w^(1).
7. **P_256 is a bigger change than the note suggests.** [read] The existing prover already loops L0 nonces to 4,096 in one call. P_256 needs the channel, plan cursor and backend session restored to Σ_0, which `prove/execution.rs` has no support for.
8. **The Z_q sampler is specified for 32-bit q only.** [read] The profile is therefore restricted to `Q32Offset99`, reduced-evaluation levels, one group, unchunked.
9. **"Admits on y" is ambiguous about the cap.** [read] soundness-final E2/R8 could be read as testing the L2 cap on y; completeness-final Definition A (A3) tests the digit interval on y and the cap on z. The patch follows Definition A.
10. **Schedule artifact.** [read] The `.aks` file has no field for an offset profile, retry policy or (λ_FS, Q_max). R10 needs a format change, not only a value change.

## Not checked

- Clippy with `-D warnings`, `--locked`, debug-mode tests, and the verifier-only feature configurations.
- The `transcript-blake2b` and `keccak256-digests` builds.
- Peak memory under the patch; prove times are single samples on a machine shared with arm B's builds.
- More than one run per input. No fold-nonce rejection under offsets was forced, so the retry path with offsets ran only if it occurred naturally.
- Variant Q, P_256 and C1 in code.
- Whether arm B's m_τ and window rule match mine.
- Forward `git apply` of the patch on a clean checkout (only the reverse check ran).

## Commands (exit codes)

| command | exit |
|---|---|
| `git -C /tmp/akita-w2/akita worktree add /tmp/akita-swarm/s01-impl-a HEAD` | 0 |
| `cargo build -j 4 --release -p akita-pcs --example fprime_e2e` (unedited, `build_baseline.log`) | 0 |
| `/tmp/akita-swarm/s01-bin/run_baseline.sh` (4 inputs) | 0, 0, 0, 0 |
| `cargo build -j 4 --release -p akita-pcs --example fprime_e2e` (patched, `build_fprime.log`) | 0 |
| `RUST_MIN_STACK=268435456 FPRIME_INPUT={random,zero,dig64,ext} ./target/release/examples/fprime_e2e` | 0, 0, 0, 0 |
| `FPRIME_TAMPER_STRIDE=16 RUST_MIN_STACK=268435456 FPRIME_INPUT=random ./target/release/examples/fprime_e2e` | 0 |
| `TMPK0={all,stage1,stage2}` and `TMPK0P=1` with the same run (temporary hooks) | 1, 1, 1, 1 (intended rejections) |
| `cargo build -j 4 --workspace --release` | 0 |
| `cargo test -j 4 --release --workspace --no-fail-fast` (before vector update) | 101 |
| same, after vector update | 0 |
| `git diff HEAD > offset/swarm/s01-impl-a/fprime.patch`; `git apply --check -R` | 0 |

Existing files modified in the worktree are listed in the patch. Nothing outside `/tmp/akita-swarm/s01-impl-a`, `/tmp/akita-swarm/s01-bin` and `offset/swarm/s01-impl-a/` was written, and nothing was committed.
