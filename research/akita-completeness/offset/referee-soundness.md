# Referee report on the soundness of variants Q and F' at configuration C1

**Goal.** The offset edit to Akita (ePrint 2026/1983) is acceptable only if the edited protocol is proved knowledge sound. This report referees [soundness.md](soundness.md) and [soundness-fprime.md](soundness-fprime.md) for the fp32_dense direct schedule at C1 (published caps, L5 cap 1,603,011,704).

**Judgment. Established except for named gaps.** I looked for a soundness break at every step where the extractor combines transcripts, and found none. The offset cancellation, the shifted norm check, the shifted-witness target and the Module-SIS inventory at C1 all hold. Two gaps stand between the documents and a soundness theorem for a deployable protocol. They are the realization of the offset oracle (G1) and the missing Fiat-Shamir profile (G2). Three statements in the documents are wrong as written, and none of them affects soundness.

**Counts.** 14 VERIFIED, 3 WRONG (none breaks soundness), 5 GAP, 7 NOT CHECKED. The verified findings are indexed at the start of Section 3.

**Scope.** The verdict covers the direct schedule only. It is relative to the paper's own theorems, which I read for the hypotheses the edit touches and did not re-prove. Nothing is implemented, so no implementation was reviewed.

Paper line numbers refer to `refs/akita.txt`. Code references are to `/tmp/akita-w2/akita` at 999b59f0. My checks are in `referee-soundness/referee_checks.py`, with output in `referee-soundness/referee_checks.log` (23 checks, exit 0, run with `python3 -I`).

## 1. Gaps, most severe first

### G1. The offset oracle is proved only in a form the code does not have (GAP)

- **What is proved.** Both documents treat H_off as a function in the auxiliary environment of Theorem 10.17, keyed by a digest of the absorbed messages (R2, R6). In that model the argument is complete. The proof of Theorem 10.17 fixes aux first and never reprograms it (line 8844), so every extraction step holds for each fixed H_off.
- **What is missing.** The Akita transcript is a duplex sponge with no side digest of the absorbed messages. The documents name this as G1 and U1 and leave it open. No concrete derivation is specified, so the object the theorem speaks about does not exist yet.
- **Missing lemma for a clone-squeeze derivation.** Offsets become answers of the challenge oracle at a new address of the fold-challenge key. Definition 10.16(i) requires every coordinate of an indexed stage to branch with arity 2 (line 4786). The lemma must extend Definition 10.16 and Theorem 10.17 to a coordinate that is never branched and has weight zero, and show that Lemma 10.2 programs one coordinate stream without touching it.
- **Does the argument survive resampling?** I believe it does, but this is my reading, not a proof in the documents. An indexed extraction stage replaces one table entry (line 8908), so siblings keep the offset entry. A checkpoint retry redraws only the message subtree Sub(i) of the α key (lines 8869 to 8878). Every offset that the test at α reads has a key strictly before i. These are T_h, E_h and the fold-h nonce key, which is also the key of T_{h+1}. The offsets that a retry does redraw (E_{h+1}, the fold-(h+1) key) enter only the second certificate's own rows and never the compared source.
- **Consequence if realized wrongly.** An offset squeezed after the fold challenge, or after the C_{W,h+1} absorb, differs between siblings. The documents' own counterfactual then applies (soundness-fprime.md 2.3).

### G2. No Fiat-Shamir profile exists, so the hypothesis of Theorem 10.46 is not met (GAP)

- Theorem 10.46 is stated for an admissible schedule with a recorded pair (λ_FS, Q_max) and for provers with Q ≤ Q_max (lines 6284 to 6287). Neither the paper nor the code records such a pair. soundness-fprime.md Section 4 says this (U2), and I confirm it by search.
- **Where the restart policy enters.** It enters no term of (210). It enters only S2 (line 4011), through the honest query count. With 256 root phases the count is at most 2^41.61, against 2^33.83 for the sequential prover, so Q_max must rise by 7.78 bits. Under the paper's budget (195) that costs 7.78 bits of λ_FS.
- **Missing.** A recorded (λ_FS, Q_max) with Q_max ≥ 2^41.62 bound into the digest (R10), and an evaluation of (214) for this schedule. The document's inputs 2^19 hashes per search and 498 once-only sites are cited from a file outside the archive (U7).
- This gap exists in the published scheme too. The edit widens it by a known amount and does not create it.

### G3. The edited norm check is not written out through (90) to (93) (GAP, low)

- soundness-fprime.md 1.2 edits (81), (83), (86), (87) and (88), and says the leaf uses z̃_0(r_v) − õ(r_v). It does not restate the binding identity (92) or the merged sum-check (93).
- The binding summand P_bind is linear in the witness, like the relation term. An implementer who applies realization (b) to the whole linear term shifts the binding too. If the leaf then subtracts õ again, the norm check certifies ‖Gŷ − 2o‖² while the A row reads Gŷ − o. That violates R5 and enlarges the true radius.
- **Missing.** One line that fixes the convention. Either P_bind stays unshifted and the leaf subtracts õ(r_v), or both are shifted and the prover sends the shifted evaluation. Both are sound. The multilinear identity that makes the first one work is checked in `referee_checks.log`, part 4.

### G4. Recursive (offloaded) schedules and chunked folds are argued, not proved (GAP, outside C1)

- soundness.md G10 and soundness-fprime.md 5.3 argue the offloaded edge of `fp32_dense_recursive`. The missing lemma is Lemma 9.1 and Lemma 10.39 restated with offset partial openings on the setup group and with the canonical reference (162) unchanged.
- soundness-fprime.md 5.6 closes chunking "under this reading of (227) to (231)" without re-deriving those rows. The missing lemma is Theorem 11.2 with the primed aggregate rows.
- Neither is used by the fp32_dense direct schedule. C1 has `recursive_stage3=[0, 0, 0, 0, 0]`.

### G5. Everything rests on the paper's quoted results (GAP, inherited)

The documents re-prove only the edited steps (G9, U4). I read the statements and proofs of Lemma 10.23, Corollaries 10.25, 10.26 and 10.32, Proposition 10.29, Theorem 10.31, Lemma 10.42, Proposition 10.44, Theorem 10.45 and the extractor of Theorem 10.17 for the hypotheses the edit touches. I did not re-prove them.

## 2. Wrong statements (none breaks soundness)

### W1. soundness.md Lemma 2.1(c), the u_t line (WRONG, completeness side only)

- **Statement.** "u_t: V = A s, from the blocks of w^(h), all fixed before fold h−1's nonce."
- **Why it is false.** w^(h) contains the digits of fold h−1's response, which depends on the fold challenge c_{h−1}. That challenge is read after the nonce (Figure 4, steps 2 and 3, line 2807; soundness-fprime.md 1.4, steps 2 to 4). Under F' the block also depends on o^(h−1), which is H_off at the same key with another tag.
- **Effect.** The lemma's conclusion survives, because c_{h−1} is an H_FS value and o^(h−1) is an H_off value at an input other than x. No soundness step uses this lemma. Completeness proofs that cite it should not rely on "fixed before the nonce".

### W2. soundness.md 3.6, lift route (WRONG, harmless)

- **Statement.** The offset term õ "has degree below d".
- Section 1.3 of the same note puts the term in unreduced, as c_i(X)·u_i(X), with degree up to 2d − 2. The two sections contradict each other.
- **Effect.** None on the bound. The lifted residual still has degree below 2d_max, so k_ring = 2d_max holds.

### W3. Two claims about the scripts (WRONG, harmless)

- soundness.md 3.2 says the toy check `compression` covers the two-offset case of the binding chain. The script checks only that one digit vector recomposes to x (algebra_check.py lines 264 to 272). The chain itself is three lines of algebra and is correct.
- soundness-fprime.md says rows_check.py runs 24 checks. It runs 23.

## 3. The eight review items

**Verified findings.**
1. Sibling extraction (Theorem 10.31, Corollary 10.32) reads shared offsets.
2. Weak binding (Lemma 10.23) holds across attempts with different response offsets.
3. The call sites of Corollary 10.25 are complete, and each one is covered.
4. Tensor-prefix leaves (Lemma 10.28) share the offsets of their payload.
5. The checkpoint collision (Proposition 10.44) reads shared offsets, and H_off stays fixed in Theorem 10.17.
6. The terminal (Proposition 10.29) and the root binding (Theorem 10.45) involve no offset.
7. No digit vector is read under two offsets, and no key follows the challenge that tests its row.
8. The shifted norm check certifies the true squared norm, with no interval gap and no lift overflow.
9. The coefficient-route radii at L2 and L3 are unchanged.
10. Realization (b) preserves the relation exactly, and U3 holds in the paper's row list.
11. The Fiat-Shamir bound is unchanged in the auxiliary-oracle model.
12. The Module-SIS inventory at C1 is the published one.
13. The reduction B_I may sample H_off (Lemma 10.20).
14. The scripts reproduce their logs, and the code's transcript order matches the documents.

### Item 1. Offset cancellation in extraction (VERIFIED)

For each step I identified the two transcripts compared, the offsets that enter the comparison, and their keys.

| Step | Transcripts compared | Shared prefix | Offsets in the comparison | Result |
|---|---|---|---|---|
| Theorem 10.31 and Corollary 10.32, siblings | children of one fold-h node | through the fold-h nonces (Definition 10.30(i), line 5446) | u_t, u_F (key T_h), u_e, u_H (key E_h), o^(h) (fold-h key) | all shared. VERIFIED |
| Same step, digit paths (line 5487) | the same children | same | u_F and u_H inside (105'), (106'), (47') | shared. VERIFIED |
| Lemma 10.23, two weak openings | openings from "different transcript prefixes" (line 5214) | the stage input of the node that compares them | u_t in A s = G t̂ − u_t. The products ι(c̄)s are differences inside one sibling pair | u_t shared. o cancels inside each pair. VERIFIED, and checked on a planted kernel vector (`referee_checks.log`, part 3) |
| Definition 10.30 and line 5918, openings under one outgoing commitment | leaves below one fold child | through C_{W,h+1} | u_t, u_F of T_{h+1} | key is the fold-h nonce key, before C_{W,h+1}. VERIFIED |
| Lemma 10.28, tensor-prefix leaves (line 5369) | leaves of one receiver's tensor tree | through C_{W,h}, before the first tensor challenge | u_t, u_F of T_h. The leaves have different E_h and fold-h keys | the source reads only T_h. VERIFIED |
| Proposition 10.44, checkpoint collision (line 6172) | two certificates with the same input at α_h | through C_{W,h+1}. Later messages may differ | u_t, u_F of T_{h+1} in the successor source | shared. The differing offsets (E_{h+1}, fold h+1) are outside Src. VERIFIED |
| Proposition 10.29, terminal | 1 + B_term children | through the clear partials | none | VERIFIED |
| Theorem 10.45, checkpoint at ℓ0 (line 6248) | two certificates with one first message | first message only | none in the root source (R1) | VERIFIED |

- **No pair differs before an offset's key.** Definition 10.16 applies Comb only to certificates that share a stage input (item (iv)) and Coll only to certificates with ξ_ℓ(y) = ξ_ℓ(y′) (item (vi)). The extractor enforces both (lines 8862 to 8888).
- **H_off is fixed, not resampled.** See G1 for the resampled case.
- **Code order.** The verifier reads the fold response and proof of work, derives the challenges, and only then receives the successor payload (`akita-verifier/src/fold/mod.rs` lines 110 to 119, `akita-types/src/transcript_grinding/replay.rs` lines 581 to 600). This matches soundness-fprime.md 1.4.
- **One caution.** The last clause of Theorem 10.31 says the extracted source is unique relative to φ_h, the commitment alone (line 5471). Under variant Q that clause is false for a successor commitment, because the relation also depends on u_t and u_F. The documents replace φ by φ^off and list the call sites. The list in soundness.md 3.4 is labelled argued. I rebuilt it by searching the paper, and it is complete (item 2).

### Item 2. Binding with offsets (VERIFIED)

- **Sites in the paper where sources of one commitment are compared.** By search for Corollary 10.25, Lemma 10.23 and the phrases for repeated commitments, they are lines 5359 and 5369, 5431, 5458, 5472 and 5513, 5903, 5919, 5946, 6134 and 6166, 6173, 6250, 6905 and 6936 (chunked), and 3900 and 8732 (setup reference). soundness-fprime.md E4 lists the same lines apart from the chunked ones, which E8 covers.
- **Each site is covered.** Every site compares under a common stage input that contains the commitment's creation key, or compares an object with no offsets (root, terminal, setup reference).
- **Same digits under two offsets.** G t̂ is read by one row only, (104'). The other rows read t̂ raw. ê is read by two rows under the same u_e. Reading one digit vector under two inner offsets gives A(s − s′) = u′ − u, which is not a kernel vector. No site in the direct schedule does this.
- **An offset the prover controls after the challenge.** Every key precedes the challenge that tests its row. T_h precedes c_{h−1} itself. The prover may choose nonces to steer the offsets. That buys nothing, because no extraction step uses their distribution.
- **One commitment at two sites.** C_{W,h} is created once, at fold h−1 step 3, and consumed once, by fold h. The root commitment may occur in several groups and carries no offset (R1). Line 2606 confirms that a repeated handle reuses the committed t̂.

### Item 3. Shifted norm check and range test (VERIFIED)

- **Certified quantity.** The shifted limbs give Σ_u (Gŷ − o)_u² over Z. This is the squared norm of the integer response that the A row reads, and Corollary 10.26 uses centred lifts of exactly that response (line 5278).
- **No interval gap.** The range check enforces every digit in [−b⋆/2, b⋆/2 − 1]. At L4 and L5, b⋆ = b_z = 64, which I confirmed from Δ_f = 4,095 and from the planner rows (`fold=base2^6x2`, `open=base2^6x6`). The verifier samples o in [−32, 31] itself. So |ŷ_0 − o| ≤ 63 is forced, and the norm argument assumes nothing more.
- **Lift bound against q** (`referee_checks.log`, part 2). q/2 = 2,147,483,598.

  | Stage | Block | (0,0) | (0,1) | (1,1) |
  |---|---:|---:|---:|---:|
  | L4 | 4,096 | 16,257,024 | 8,257,536 | 4,194,304 |
  | L4 | 32,768 (one block) | 130,056,192 | 66,060,288 | 33,554,432 |
  | L5 | 4,096 | 16,257,024 | 8,257,536 | 4,194,304 |
  | L5 | 16,384 (one block) | 65,028,096 | 33,030,144 | 16,777,216 |
  | T | none | clear response, no lift | | |

  The code fixes the block at min(no-wrap limit, 4,096, length) (`akita-params/src/sis/physical_l2.rs` lines 11 and 230 to 243). The direct route stays inadmissible at both levels.
- **Nonce choice.** A prover cannot pass a too-long response by choosing the nonce. The check is exact for every offset in the window, and the offset is recomputed by the verifier.
- **Levels L2 and L3.** These are coefficient routes with no norm check. Only response differences enter their instances, and the offset cancels in them. No instance uses the single-response envelope (77), as soundness-fprime.md 2.1 claims. The paper's radius is 4ωΔ_f (line 5609).
- **Pre-existing observation, not caused by the edit.** The verifier's claim bound and the block rule use fold_basis/2, not b⋆/2 (`akita-verifier/src/stages/physical_l2_norm.rs` line 182). They agree here because b_z = b⋆.

### Item 4. The A-row target through the fused sum-check (VERIFIED against the paper)

- **Exactness.** Realization (b) replaces w̃·m_τ by (w̃ − ũ)·m_τ in (125). Over the Boolean cube this is M(α)(w − ū) = y(α), which is every row of Figure 5 with the plane-0 response cells shifted.
- **U3 holds in the paper.** In Figure 5 the response z_g appears only in rows 1 and 2, the fold-evaluation and inner-consistency rows (lines 3311 to 3334). Rows 3 to 6 read t̂, ê, chain digits and the scalar row. So the shift changes exactly (103) and (104). I did not check the code's weight tables.
- **Offloaded folds.** The verifier's last check uses m_τ(r_2) = m_local(r_2) + σ_S unchanged, then multiplies by v_W − ũ(r_2). Stage 3 and σ_S are untouched.
- **Tensor-structured weights.** The fold row is linear in z for any public a, so aᵀ(Gŷ − o) follows from the same shift.
- **Timing.** ū is fixed before α. Theorem 7.4 needs the witness and every target fixed before α (line 3551), so k_ring = d stands.

### Item 5. The Fiat-Shamir bound (VERIFIED in the auxiliary-oracle model; G1 and G2 open)

- **Query count.** Q counts H_FS queries. Queries to an auxiliary oracle are not charged, as for H_setup (line 5816) and the digest oracles (line 6348).
- **Stage encoding.** Offsets are not absorbed, so the message keys and challenge addresses are the paper's.
- **Conditional sampling.** Lemma 10.14(ii) is needed only at fold challenges (line 4331). The offset is not part of that answer in the auxiliary-oracle model.
- **Sum-check shapes.** Degrees, round counts, N_pair and k_ring are unchanged, so ε_int is the same expression.
- **Restart policy and query limit.** They enter S2 and S3 only (G2). The verifier accepts the same nonce ranges, and |C^acc| is not shrunk.

### Item 6. Module-SIS at C1 (VERIFIED)

- **Radii.** η² = 64·13²·S_max. L4 gives 2^42.932, L5 at C1 gives 2^43.979, T gives 2^43.481. All three stay inside the published keys 2^43, 2^44 and 2^44. The L5 cap has 1.46% room below the key boundary 1,626,496,490.
- **Bits.** The planner reports 173.840, 195.835 and 195.835, the published values, and a schedule minimum of 169.070 (`completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv`). An independent core-SVP estimate with cost 0.265·b gives 174.1, 196.1 and 196.1 (`referee_checks.log`, part 1). The 0.265 model is my inference from the match.
- **Coefficient-route instances.** They are unchanged by the edit, because their radii use Δ_f only. I did not recompute their bits.

### Item 7. Sections labelled "argued"

| Section | Is it a proof? | Status |
|---|---|---|
| soundness.md 1.1, oracle realization | No | GAP G1 |
| soundness.md 1.2 and 3.10, offloaded schedule | No | GAP G4, outside C1 |
| soundness.md 2, nonce before the C_{W,h} absorb | Closed by code reading in soundness-fprime.md 1.4 | VERIFIED (item 1) |
| soundness.md 3.4, call sites of Corollary 10.25 | An enumeration. I rebuilt it from the paper | VERIFIED (item 2) |
| soundness.md 3.8, terminal | Redone in soundness-fprime.md 5.1. The terminal rows carry no offset | VERIFIED |
| soundness.md 3.9, checkpoints | Proof given aux. Lemma S is correct | VERIFIED |
| soundness.md 3.11, Fiat-Shamir | Proof in the aux model | VERIFIED, with G1 and G2 |
| soundness.md 3.12, families and chunking | Families follow from the digest binding. Chunking is not re-derived | GAP G4 for chunking |
| soundness.md F3 and soundness-fprime.md 5.7, adaptive requests | Soundness part is a proof. The rest is completeness | NOT CHECKED |
| soundness-fprime.md 1.1, U3 | True in the paper's row list | VERIFIED (item 4) |
| soundness-fprime.md 2.6, B_I samples H_off | Lemma 10.20 lets B sample (z, O) independently of S (line 5017) | VERIFIED |
| soundness-fprime.md 4, k_g = 1 and E_plan ≤ 2^16 | No | NOT CHECKED, feeds G2 |

### Item 8. Toy-ring scripts (VERIFIED as rerun; coverage is narrow)

- **Rerun.** All five scripts exit 0. The outputs are byte-identical to the stored logs. algebra_check.py passes 17 checks and rows_check.py passes 23.
- **What they test.** Honest row identities with offsets. One sibling pair with a shared offset. The kernel identity of Lemma 7.3. The shifted-limb reconstruction on random digits and one corner. Four counterfactuals (late offset, second offset, lift overflow, unreduced target).
- **What they do not test.**
  - No comparison across different prefixes. Every extraction in the scripts uses one honest source, so the collision branch of Lemma 10.23 is never exercised. My part 3 does this with a planted kernel vector.
  - No compression binding chain (W3), no checkpoint, no sum-check, no multilinear evaluation.
  - Realization (b) is checked for the A rows only, not for the fold row.
  - Only b = b⋆ and δ_f = 2. The two-digit window at L2 and the case b_z < b⋆ are not run.
  - sis_fprime.py asserts radii and keys and copies the bits from the planner. It never reads the C1 plan.

## 4. What changes from C\* to C1

soundness-fprime.md was written for L4 ×1.02, L5 ×4 and T ×1.3. Its argument covers C1. No step depends on the cap values except the three Euclidean instances.

| Statement in soundness-fprime.md | At C1 |
|---|---|
| L5 moves to key 2^46 and 173.575 bits | L5 stays at key 2^44 and 195.835 bits. I(sch) is the published inventory key for key |
| The L5 cap exceeds q and is admissible only on LimbGram | The cap 1,603,011,704 is below q. LimbGram is still required, because U_dir′ ≥ q |
| 73,822 bytes | 73,231 bytes. The cap keeps the published 31-bit encoding width |
| T cap ×1.3, Rice payload discussion | T is at its published cap, so nothing changes |
| N = 256 is a recommendation | completeness-v2.md adopts it. The count 2^41.61 and the 7.78 bits are those of Section 4 |
| Completeness remarks in Section 4 cite completeness.md Theorem 4.1 | Superseded by completeness-v2.md. They are not soundness steps |

## 5. Not checked

1. The full proofs of Appendix E.1 and E.2, and of Lemma 4.3.
2. The offloaded schedule `fp32_dense_recursive` and the chunked folds of Section 11.
3. The bits of the four coefficient-route instances.
4. The inputs 2^19 hashes per search and 498 once-only sites (U7), the argued counts k_g = 1 and E_plan ≤ 2^16, and the planner regeneration.
5. The code's digit-plane layout and relation weight tables (`setup_index_weight.rs`, `relation.rs`, `witness.rs`).
6. Any implementation of the edit, including R7, R10 and the side digest.
7. Completeness and the adaptive-request flag F3.

## 6. Files

| Path | Content |
|---|---|
| `offset/referee-soundness.md` | this report |
| `offset/referee-soundness/referee_checks.py`, `.log` | C1 radii, keys and a core-SVP estimate. Lift bounds. A planted-kernel test of Lemma 10.23 under two response offsets. The multilinear identity for the shifted limb |
