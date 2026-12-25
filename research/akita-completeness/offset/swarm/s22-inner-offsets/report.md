Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

# s22-inner-offsets: ISSUES

The full edit (F′ with inner offsets, P_256, C1) now runs end to end at fp32 dense 30 vars and every DONE-WHEN item (a)–(f) was run and passed. It is ISSUES rather than PASS because of the limits and specification findings below, not because of a failing run.

Base: research worktree b58160461, Akita 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, worktree `/tmp/akita-swarm/s22-inner-offsets` (uncommitted, on top of arm B's `fprime.patch`).

## Possible errors in the paper or notes (read these first)

None found in the proofs. Three places where the specification is silent or the implementation departs from a reader's likely expectation:

1. **Which groups carry commitment offsets is unspecified.** [run] With setup-prefix or precommitted groups at a level, only the level's own group (the one committed at fold h−1) can carry u_t, u_F1, u_F2; the others were committed before T_h existed. My first version applied them to every group and four workspace tests failed in the prover self-check. I fixed it: commitment offsets apply only to the own group, tagged with its index at level h. C1 has one group, so the 30-variable runs are unaffected.
2. **Row (102′) does not say which challenge or basis.** [read] The packing consistency row at L0 and L1 uses the canonical challenge in the subring R_s evaluated at α, with one coordinate plane per element β_t of the canonical basis of F_{q^4}. I fixed it that way (formula below).
3. **A prover that omits an inner offset is stopped by its own final check, not by the verifier.** [run] All 25 omission cases end with "relation session final claim disagrees with its folded oracle" and no proof is emitted. The verifier-side statement is covered by the skip controls instead.

## What runs (release, `RUST_MIN_STACK=268435456`, `-j 6 --offline`)

| Command | Exit | Result |
|---|---|---|
| `cargo build -j 6 --offline --workspace` | 0 | 0 warnings |
| `cargo test -j 6 --offline --release --workspace --no-fail-fast` | 0 | 2,122 passed, 0 failed, 19 ignored |
| `cargo clippy -j 6 --offline --workspace --all-targets -- -D warnings` | 0 | clean |
| `cargo check -j 6 --offline -p akita-verifier --no-default-features --features transcript-keccak` | 0 | |
| `cargo build -j 6 --offline --release -p akita-pcs --example fprime_e2e --features logging-transcript,offset-negative-controls,restart-controls` | 0 | |
| `zsh run-matrix.sh /tmp/akita-swarm/s22-inner-offsets <logs>` | 0 | 15 runs, below |

All of these were rerun on the final source; the patch file hashes identically to `git diff 999b59f0` of the tree that was built and run (sha256 d583998e…4942). `git apply --check` on a clean 999b59f0 worktree: exit 0.

- **(a) Tests.** [run] Changed known-answer tests are arm B's five, none new: akita-transcript `tags_are_the_padded_protocol_names`, `transcript_has_a_known_answer`, `commitment_digest_has_a_known_answer`; akita-sumcheck `arithmetic_cutover_preserves_proof_and_challenges`; akita-types `committed_group_tests::commitment_digest_has_a_known_answer`. Test files edited for new signatures only: akita-cpu-backend `relation_tests.rs`, `relation_tests/portable_compression.rs`, `coefficient_packing_terms_tests.rs`, `witness_build/coefficient_packing.rs`; akita-prover `tests/external_backend.rs`; akita-pcs `tests/dynamic_backends/private_cpu.rs`. The count is one above arm B's 2,121: three new reference-vector tests, minus two debug-only `should_panic` tests that do not exist in release.
- **(b) End to end.** [run] random seed 1, random seed 2, all-zero, dig64: exit 0, `verified=true`. Every run reports 29 sites, `inner_total=619520`, `response_total=245760`, equal to E1. Per-site lengths, L0 to L5:
  - u_e: 262,144 / 56,320 / 3,840 / 1,536 / 1,024 / 896
  - u_t (L1–L5): 225,280 / 38,400 / 12,288 / 7,168 / 7,168
  - u_F1 (L1–L3): 1,024 / 256 / 256; u_F2 128 each
  - u_H1 (L0–L3): 256 each; u_H2 128 each
  - response (L2–L5): 131,072 / 65,536 / 32,768 / 16,384
- **(c) Negative controls.** [run] Identical in all four runs, zero bad proofs accepted:
  - Verifier skipping one subtraction rejects the honest proof for each of the seven row families: Inner, Consistency, ScalarOpening, Outer, OuterChain, Opening, OpeningChain.
  - Scalar rows reading u_e in a different coordinate order than the consistency rows: rejected. Restored verifier accepts.
  - Prover omitting one inner offset: 25 of 25 (level, object) cases rejected, by the prover self-check as noted above.
  - Byte sweep 61 of 61 rejected; 12 response-limb tampers rejected; arm B's two convention controls rejected.
- **(d) Forced restarts.** [run] All give verifying proofs with full site counts:

| Case | Input | Root phases | Bytes | Exit |
|---|---|---|---|---|
| stage exhaustion L3 ×2 | random s1 | 3 | 70,745 | 0 |
| stage exhaustion L1 ×3 | zero | 4 | 70,772 | 0 |
| stage exhaustion L0 ×1 | random s2 | 2 | 70,757 | 0 |
| stage exhaustion terminal ×1 | dig64 | 2 | 70,690 | 0 |
| field-pool failure L2 ×2 | random s1 | 3 | 70,745 | 0 |
| field-pool failure L0 ×1 | dig64 | 2 | 70,690 | 0 |
| exhaustion L1 ×256 (abort expected) | zero | 256 | none | 1 |

  The abort message reads "fold grind exceeded 0 joint attempts"; the count in that message is wrong (arm B's text, not changed).
- **(f) Oracle vectors.** [run] `reference_vectors` in `crates/akita-transcript/src/offset.rs`: 3 tests pass, covering the 17-digest chain, 25 Z_q sites (total 619,520) and 8 response-window sites from s03.

## Size table (bytes) [run]

| Input | Unedited (v8) | Inner offsets zeroed (≈ arm B) | Full edit |
|---|---|---|---|
| random seed 1 | 70,788 | 70,760 | 70,726 |
| random seed 2 | 70,757 | 70,759 | 70,767 |
| all-zero | 68,507 | 70,730 | 70,727 |
| dig64 | 70,715 | 70,746 | 70,758 |

On random and dig64 the full edit is within ±62 bytes of the unedited protocol, in both directions. On all-zero it is 2,220 bytes larger: the unedited protocol's data-dependent saving disappears. That loss is already present with response offsets alone (70,730).

Verify time is about 46 ms against 8 ms for the unedited binary on the same input; arm B measured about 16 ms. Peak memory is about 8.6 GB.

## Low-digit statistics [run]

Chi-square of the lowest balanced digit against uniform, per (object, base). Objects: 2 = u_t, 3 = u_F1, 4 = u_F2, 5 = u_e, 6 = u_H1, 7 = u_H2. Counts sum to the E1 totals (object 2: 290,304; object 5: 325,760).

| Object, base (dof) | Full: random s1 | Full: zero | Full: dig64 | Zeroed: random s1 | Zeroed: zero | Zeroed: dig64 |
|---|---|---|---|---|---|---|
| 2, 2^4 (15) | 16.80 | 18.26 | 12.12 | 12.95 | 3,955,200 (all 0) | 15.06 |
| 2, 2^5 (31) | 38.28 | 21.33 | 20.42 | 41.40 | 96,238 | 29.23 |
| 2, 2^6 (63) | 60.55 | 67.27 | 71.32 | 66.56 | 53.43 | 54.30 |
| 3, 2 (1) | 0.02 | 4.59 | 0.01 | 0.51 | 1,086.76 | 0.17 |
| 4, 2 (1) | 0.51 | 2.34 | 0.09 | 0.84 | 189.84 | 0.67 |
| 5, 2^3 (7) | 2.40 | 1.94 | 10.32 | 1,032,925 | 1,835,008 (all 0) | 1,031,905 |
| 5, 2^4 (15) | 22.12 | 5.07 | 16.80 | 839.97 | 902,400 (all 0) | 982.20 |
| 5, 2^5 (31) | 18.62 | 30.46 | 21.42 | 32.75 | 12,110 | 26.46 |
| 5, 2^6 (63) | 46.87 | 61.40 | 38.27 | 76.47 | 66.53 | 43.60 |
| 6, 2 (1) | 0.02 | 0.77 | 0.04 | 0.19 | 561.10 | 0.32 |
| 7, 2 (1) | 0.01 | 2.00 | 0.12 | 0.01 | 288.00 | 0.01 |

With offsets, every cell is consistent with uniform on every input; the largest outlier is object 3 on all-zero (4.59 at 1 dof, p ≈ 0.03, one of 33 cells). Without them, all-zero gives constant low digits, and even the random input is far from uniform for u_e at L0 (base 2^3). Random seed 2 is in the logs and looks the same. Response (object 1) low digits were not measured by me.

## O10 formulas (full text in `o10-formulas.txt`)

All indices are row-major, starting at 0, over Z_q coefficients in the power basis. The offset is added to the coefficient before decomposition. The group is in the site tag, never in the index.

- **u_t** (object 2, key T_h, L1–L5): `len = C·B·n_A·d_A`, `idx(c,i,r,J) = ((c·B + i)·n_A + r)·d_A + J`, with c claim, i block, r row of A, J coefficient in R_{d_A}.
- **u_e** (object 5, key E_h, L0–L5):
  - Trace levels L2–L5: `len = C·B·d_A`, `idx(c,i,J) = (c·B + i)·d_A + J`.
  - Packing levels L0, L1: `len = C·B·k·s`, `idx(c,i,t,u) = ((c·B + i)·k + t)·s + u`, with t the plane of basis element β_t and u the coefficient in R_s.
  - Both rows that read u_e use this one index: consistency ((102′), (103″)) and scalar opening ((100′), (101′)).
- **u_F1, u_F2, u_H1, u_H2** (objects 3, 4, 6, 7): `len = R·d`, `idx(ρ,j) = ρ·d + j`, with ρ over the digitized image's ring elements in relation-row order (B rows; first F map rows; D rows; first H map rows) and d = 128. Terminal images carry no offset. These exist only where the payload is compressed (F at L1–L3, H at L0–L3).
- **Group tags:** u_t, u_F1, u_F2 only for the own group, tag = its index at level h; u_e one site per group; u_H1, u_H2 tag 0.

Verifier shifts on the fused stage-2 claim, with `P(c,v) = c(α)·v(α)` on the lift route and `(c·v mod X^{d_A}+1)(α)` on the quotient-free route:

- (104′)/(104″): `+ Σ_r eq_r · Σ_{c,i} P(c_{c,i}, u_t[c,i,r])`
- (103″): `+ eq_cons · Σ_{c,i} P(c_{c,i}, u_e[c,i])`
- (102′): `+ eq_cons · Σ_{c,i} c_{c,i}(α) · Σ_t β_t · Σ_u α^u · u_e[c,i,t,u]`
- (101′): `+ eq_trace · Σ_c γ_c · Σ_i L_i · Σ_J tr[J] · u_e[c,i,J]`
- (100′): `+ w_scalar · Σ_c γ_c · Σ_i L_i · Σ_t β_t · Σ_u tail_u · u_e[c,i,t,u]`
- (105′), (106′), (47′) for F and H: `− Σ_ρ eq_ρ · u[ρ](α)`

Signs follow Akita's row orientation: A, consistency and scalar rows +; B, D and map rows −. Flipping any one made the prover's final check fail during development [run, with debug toggles since removed].

## Other specification findings

- **E_h position.** [read] E_h is taken as the side digest immediately before the OpeningPayload send/receive on both sides; I did not trace every absorb between the public values and that point.
- **u_e is derived twice by the verifier at trace levels** (once per row), visible as `derivations=2` at L2–L5. This is a cost, not a correctness issue.
- **L4 and L5 have no chain offsets**, because their payload is not compressed. This matches E1.
- **Other fields get no inner offsets.** The sampler is defined only for q = 2^32 − 99; under protocol version 9 any other field runs with response offsets only, silently.
- **A compression chain with other than two maps is rejected** with an error.
- **Restarted phases share proofs.** The restart-pool and restart-exhaust runs that end at the same phase on the same input give identical sizes (70,745 and 70,690), consistent with the restart key depending only on the phase. [argued]

## Restart triggers

- **Field-pool failure:** located at the prover's `ProverChannel::challenges` ("field challenge codec rejected the message length or exhausted its pool"). The restart is wired only for draws through `grinded_ext_challenges`. Draws inside sum-check rounds (`crates/akita-sumcheck/src/proof_stream.rs:499`, `:641`) bypass it and still abort.
- **Zero tensor factor:** not implemented; it stays specification-only (completeness-final.md §6.3).

## Not checked

- Chunked witnesses (num_chunks > 1) and multi-claim groups at 30 variables. Multi-group levels are covered only by the fp32 workspace tests.
- XOF head/tail lines, the hunt vectors, toy moduli and core cases from s03.
- Known answers under `transcript-blake2b` and `keccak256-digests` (stale since arm B, not built).
- A verifier-side rejection of a proof from a prover that omits an offset and also skips its self-check.
- Whether the 3× verify time can be recovered.

## Files

All in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s22-inner-offsets/`:

- `fprime-full.patch`
- `o10-formulas.txt`
- `run-matrix.sh`
- `logs/` (workspace-build, workspace-test, clippy, check-verifier-only, example-build, e2e-*, zeroed-*, restart-*, baseline-*)

Main new source file: `/tmp/akita-swarm/s22-inner-offsets/crates/akita-types/src/proof/inner_offset.rs`. The unedited baseline numbers come from arm B's read-only v8 binary at `/tmp/akita-swarm/s02-impl-b/.baseline/target/release/examples/fprime_e2e`.
