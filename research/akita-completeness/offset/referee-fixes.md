# Independent check of the fix-round claims (fixes-final/CHANGES.md)

Goal: try to break the claims that the fix round for referee-final.md added and no referee has read, above all the headline move from "below 2^-129" to "below 2^-162.05".

Labels: [run] a program in `referee-fixes/` or a new example under `/tmp/akita-w2/akita` ran with exit 0. [read] read in the pristine sources (`git show HEAD:` at 999b59f0) or the paper. [exact] exact decimal arithmetic. [argued] a written argument with no script. [not done] not checked.

## Possible errors, first

1. **SF 6.4, "Completeness. k ≠ 1 rejects the honest prover" is true only for the convention-N prover.** The bullet, and N4 at SF 782 ("rejects the honest prover"), read as if a k = 0 or k = 2 protocol could not be complete. The note's own `soundness-final/final_checks.py` part 2 shows the opposite. Its first loop accepts the *matching* prover for every convention, k = 0 and k = 2 included ("the matching prover is accepted and E_resp = ‖Gy − k o‖²", PASS). A k = 2 protocol whose prover admits on ‖z − o‖² ≤ S_max, or a k = 0 protocol whose prover admits on ‖y‖² ≤ S_max, is complete. What the check "convention-N prover rejected by the k = 2 and k = 0 verifiers, 6 of 6" shows is that a k = 1 prover is rejected by a k ≠ 1 verifier, which holds by construction. So completeness gives no reason to exclude k ≠ 1. The only reason that stands is the first bullet: hypothesis C1 of Definition 9.2 fails as written. This is a wording error. Theorem F uses only k = 1 (R7, P9, Proposition G3), and neither theorem depends on the bullet. [read; run of final_checks.py by the fix round, its part 2 first check]
2. **`code_facts.py` part 1 mislabels `akita-types/src/setup_claims/transcript.rs:132`** as "standalone setup-claim transcript, own channel". Line 132 is the `public_bytes` call in `bind_outer_statement`, whose own doc comment says "Bind ... in the outer proof stream". It is called on the main channel at `akita-prover/src/protocol/prove/execution.rs:371` and `prove/fold/sumcheck.rs:722`. It runs only when a setup batch is present. At C1 there is none (`setup_batch = None`, and the plan has no `SetupBatch` entry, `k5_plan_dump.log`), so the count does not change. [read; run]
3. **Several code_facts.py checks pass whatever the code says.** See check 6. None of them hides a wrong number, because the runs below measure the same quantities directly.

No error was found in K5, Lemma 1.2, L15 to L17, the γ placement or the ε arithmetic.

## 1. K5, M_0 = 0 at C1: HOLDS [run]

- **The plan, built and printed** (`referee-fixes/k5_plan_dump.rs`, run as a new example of akita-planner; `k5_plan_dump.log`). The example loads the published `artifacts/schedules/fp32_dense.aks` row for `singleton(30)` with no precommitted groups. It derives the plan through the prover's own path, `akita_config::derive_transcript_grinding_plan::<fp32::Dense>(schedule, layout, None)`. The result equals `derive_transcript_grinding_plan_from_public_shape` with the planner policy.
  - Layout: 1 group, 1 polynomial, `requires_row_batch_challenge = false`. The root is `SubringCoefficientPacking{64}` and L1 is `SubringCoefficientPacking{128}`. L2 to L5 are `EvaluationTrace`, and no level has a setup prefix.
  - There are 519 runs and 1,715 expanded queries. **Run 0 is `FoldResponse{level:0}`**, then `FoldChallengeWork{0}` and `FoldChallengeGroup{0,0}` (multiplicity 1025, which is 1,024 coordinates + 1, `transcript_grinding.rs:549`). Proof-of-work entries before run 0: **0**. Proof-of-work entries in total: **498**, which confirms the cited "498 once-only sites".
  - C1 differs from the published row only in the L5 cap. Level 0's entries are built from the root parameters, the root layout and L1's parameters only (`plan.rs:131-142`), so the cap cannot change them. [read]
- **The live transcript of a real prove and verify** (`referee-fixes/k5_events.rs`, a new akita-pcs example with `logging-transcript`; `k5_events_nv30.log`). It ran a 30-variable fp32 Dense commitment, prove and verify on the published row, and verification passed. The proof is 70,776 bytes.
  - The prover's event stream before the first `FoldResponseNonce` has 5 entries, all absorbs. They are the instance (family 13), the root commitment digest and root point (family 11), the openings (family 9) and the opening payload (family 8, ProofAtoms).
  - There are **0 `Challenge` records and 0 `GrindingNonce` records** before the L0 nonce. The verifier's stream is identical (`prover_and_verifier_event_streams_equal=true`).
- **Challenges outside the plan** [read]. I grepped every non-test source for every field-draw route: `ext_challenge(s)`, `ProofChannel::challenges`, `FieldTranscript::challenge_vector`, `challenge_scalar`, `verifier_message*` and qualified or renamed forms.
  - The only production caller of `ext_challenges` is `replay.rs:218`, inside `grinded_ext_challenges`, after `grind_query` consumes a plan entry. The `ext_challenge` callers in `akita-sumcheck/src/proof_stream.rs:499, 641` sit in `mod tests` (line 347).
  - jolt's `draw_challenges` only squeezes (`transcript.rs:208-227`). No path draws a codec-pool value without a plan entry.
  - Byte-squeezed fold challenges are not codec-pool draws. At L0 they come after the nonce and use the unrestricted family, which never runs out.
- **"A request at another site is refused"** [read]. `next_entry` (`replay.rs:116-129`) errors on a site or kind mismatch, and `grind_query` and `commit_fold_response` both call it. This holds for grinded draws only. A raw `ext_challenges(state_mut(), …)` would bypass it, so the claim rests on K2's caller enumeration, which the grep confirms.
- **F′ adds no pre-root field challenge** [read]. In SF E0 and E1, offsets come from H_off (SHAKE256) over the side digest, and H_dig and H_off are never absorbed (R2). The capped Z_q sampler is total and cannot fail. E_0's 262,528 offsets in Y_0 are charged in ε_samp, not as a pool failure.
- **ε(M_0) at the true count** [exact, `eps.log`]. ε(0) = 2^-162.05094 < 2^-162.05. For comparison, ε(1) = 2^-160.43, ε(2^20) = 2^-141.0 and ε(2^32 − 1) = 2^-129.0000000002.

## 2. Lemma 1.2, N_d ≤ 50,721,536: HOLDS [run, read]

- **Completeness of the site enumeration.** `referee-fixes/absorb_sites.py` (`absorb_sites.log`) re-enumerates the sites independently.
  - Method: it removes `#[cfg(test)]` items by brace matching, scans comment-stripped whole files so that calls split across lines are found, and searches a wider name list (`send`, `absorb`, `*_messages`, `exchange`, every `send_*` helper and `bind_outer_statement`).
  - Result: **0 absorb primitives or public-helper call sites outside akita-verifier that code_facts.py does not list.**
  - Neither jolt-transcript nor spongefish adds absorbs. jolt's `grind` absorbs the accepted counter once (`prover.rs:147-164`), and candidates are absorbed only into snapshot clones (`prover.rs:137-143`). `draw_challenges` only squeezes.
  - The `absorb_len_prefixed` calls in `akita-types/src/proof/setup.rs` feed H_setup's own SHAKE256 and are not transcript absorbs. [read]
- **Per-site counts.**
  - The live transcript at 30 variables has 40 PublicValue absorbs (bound 73), 503 ProofAtoms, 1 ProofLength, 7 fold nonces and 505 proof-of-work nonces (`k5_events_nv30.log`). That is about 1,060 absorbs against the bound of 75,246 per transcript.
  - Each preview runs `preview_fold_response` (construction, nonce word and accepted counter), `take_work`, a squeeze-only challenge draw and a backend probe, with no further transcript absorb (`fold_grind.rs:100-135, 230-245`). So 5 per attempt is right. [run, read]
- **Where 75,163 comes from.** It is `expanded_schedule_proof_bound` (`akita-schedules/src/runtime.rs:686-700`): the fixed sections, plus `terminal_response_max_bytes`, plus `nonce_max_bytes` = 1,031. My example prints 75,163 for the published row. The real 30-variable proof is 70,776 bytes. [run]
- **Could a miss matter?** No. The 2^-162.05 bound tolerates N_d < 2^42.18 [exact]. To break it, the count would have to be missing about 8·10^5 absorbs per fold attempt, or about 2^34 per transcript. The measured count is about 1,060 per transcript plus 5 per attempt.

## 3. L15 to L17: HOLD [read]; "fair independent signs" is a code fact plus model M, not an extra assumption

- **L15.** `dense/ops.rs:45-61` takes the fixed-NTT path only for 4 digits of base 2^16 (`fixed_fold_ntt.rs:17-18`). C1's L0 is base 2^7 × 5, so it takes the balanced paths at 67-89. The digit map `(field & mask) − half_b` at `decomposition.rs:44-47` gives digits in [−64, 63]. The plan row fields match.
  - The 1,024 coordinates are confirmed by `FoldChallengeGroup{0,0}` multiplicity 1025 = 1,024 + 1 [run], and the 16,384 challenge bytes in the event log are 1,024 × 16 [run].
- **L16.** The citations (`profiles.rs:37-44`, `schedule.rs:22-24, 757-761`, `commit.rs:16-20`, `recursive_kernels.rs:38`) say what the row says. `SubringCoefficientPacking{128}` at L1 [run].
- **L17.**
  - `precommitted.rs:538-545` passes `None` as the rejection for coefficient packing, and `sampler/mod.rs:82-84` maps `None` to `Unrestricted`.
  - `sampler/stream.rs:10-18` says a candidate's low w bits are the signs and the rest is the rank. An unfiltered family uses K = ⌊log2 |S|⌋, so every candidate is accepted.
  - So the signs are a fixed bit field of each K-bit candidate, and no acceptance step can bias them. That is a fact about the code.
  - Their fairness and independence follow only once the squeezed bits are uniform, which is model M (the H_FS random oracle, the G4 assumption). So L17 is "code layout + M". It adds no assumption beyond M.
- **Caveat** [argued]. "Independent of the cells, which are fixed before the attempt" holds at L0 (root digits) and at L1 (L0's kept successor, fixed before L1's attempts). The run only confirms the layout. No L0 or L1 dump of z was examined, as CF says.

## 4. Soundness W1 fix (SF 6.4, N4, Section 11): GAP in wording, Theorem F unaffected

- **True as written** [read, paper].
  - **The literal-C1 failure.** The rows read Gŷ − o, and the check bounds Gŷ − k·o.
  - **"Extraction reads only sibling differences".** Corollary 10.26's proof uses only response differences ("the response differences have norms at most 2Z₂", paper 5284-5291). Theorem 10.31 forms ι(c̄)s = z^(q,1) − z^(q,0) from children of one prefix (5485-5495).
  - **Shared offset.** The children fork at the fold-challenge query after the accepted proof-of-work nonce, so they share F_h and o^(h).
  - **The withdrawal.** The old single-response comparison is not used by Theorem F. The grep finds it only in the "Withdrawn" bullet and in part 3's printout.
  - **Unproved.** "Not a soundness attack" is an argument against one attack, not a proof for k ≠ 1. SF 633 says as much.
- **Not true as written**: the completeness bullet. See error 1.
- **Theorem F** relies on nothing withdrawn. It uses k = 1 through R7, P9 and G3. [read]

## 5. γ placement at (125′) and Lemma 3.8: HOLDS [read]

- **Oracle.** `stage2.rs` computes `γ·eq̃(r_v,x)·w(w+1)` (334-339), plus `w·(relation_weight + coefficient_packing_weight)`, plus the compression oracle (309-310). The compression oracle contains `binary_batching·eq̃_Ibin·w(w+1)` with no γ (470-476, 486-490). The trace and physical-L2 terms follow.
- **Claim.** The input claim is `γ·range_image_evaluation + relation_claim + opening_claim + physical_l2_claim` (374-377).
- **Agreement.** This matches CF (125′) at 195, the paper's (125) at 3597-3606, and Lemma 3.8's four parts, with ζ_bin·Σ = 0.
- **Not a γ issue.** The code splits m_τ1 and V into relation, trace and packing pieces. The paper combines every row of Figure 5 into m_τ1 and V, and CF follows the paper.

## 6. code_facts.py rerun and vacuous checks

- **Rerun** [run]. `python3 -I code_facts.py` exits 0, and its output is byte-identical to `fixes-final/code_facts.log` (`referee-fixes/code_facts.rerun.log`).
- **Checks that pass whatever the code says:**
  - **The `cite()` checks**, every part. Each tests that a substring occurs in a line range. Several needles are generic, such as `"None,"` (`precommitted.rs:538-545`), `"6 => &[2, 4],"` and `"len += 1;"`, so a check shows the line exists, not that the claim holds.
  - **Part 3** is citations only. Its conclusion, "So the first plan entry is FoldResponse", is a `print`, not a check. Now superseded by `k5_plan_dump.log`.
  - **`PUBLIC_ABSORBS`, `KEPT_ATTEMPTS`, `PREVIEW_STEPS` and `CONSTRUCTION_STEPS`** are hand-typed constants. So `total == 50_721_536` checks arithmetic on them, not a count from code. The enumeration step does read code, but it stops scanning a file at the first `mod tests` line, so it could miss later production code. My brace-matching enumerator found nothing missed.
  - **The part 2 digit-range check** (`(x & 127) − 64` over 16-bit x) is pure Python and does not read the code.
  - **Part 6, `any("== 1.0" in l for l in patch)`**, passes if any patch line contains that text.
  - **Same pattern in `soundness-final/final_checks.py` part 2.** The sibling check, rows' difference equals certified difference and ≤ 4·S_max, is an algebraic identity plus ‖a − b‖² ≤ 2‖a‖² + 2‖b‖², with S_max set to the pair's own maximum. It cannot fail.
- **Not vacuous:** the git-HEAD checks, the classified-site set comparison, the TSV-parsed plan facts with the Hoeffding recomputation, and the planner rerun comparisons.

## Headline

I would sign **ε < 2^-162.05 at C1**, under the note's premises: M with the G4 assumption, L, K and the cited C, including the cited abort bound B and the 498 sites. My run confirms the 498 sites and the structural premises K5 and N_d.
- K5 is now a run, not a reading.
- The margin is thin. ε(0) = 2^-162.05094 is dominated by ε_pow = 2^-162.05100, so the third decimal is the last safe one.
- 2^-129 is only the bound without K5.

## Files

- `referee-fixes/k5_plan_dump.rs`, `.log`. The plan of the published fp32 direct 30-variable row. Copy of `/tmp/akita-w2/akita/crates/akita-planner/examples/k5_plan_dump.rs`, run with `cargo run --release -p akita-planner --features catalog-gen --example k5_plan_dump`.
- `referee-fixes/k5_events.rs`, `k5_events_nv30.log`. Prove and verify at 30 variables with transcript events. Copy of `/tmp/akita-w2/akita/crates/akita-pcs/examples/k5_events.rs`, built with `--features logging-transcript` and run with `RUST_MIN_STACK=268435456 K5_NUM_VARS=30`.
- `referee-fixes/absorb_sites.py`, `.log`. Independent absorb-site enumeration.
- `referee-fixes/eps.py`, `.log`. ε(M_0) in 80-digit decimal.
- `referee-fixes/code_facts.rerun.log`. The rerun of `fixes-final/code_facts.py`.
