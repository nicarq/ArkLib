# Soundness of variant F' (response offsets) for Akita fp32_dense 30:1

**Verdict: SOUND WITH NAMED REPAIRS.** F' is knowledge sound with the knowledge-error expression of the paper's (210) under repairs R5 to R10 (Section 7), on top of variant Q's R1 to R4. The interactive error ε_int is identical term by term. The MSIS inventory changes only through the C\* caps, and the schedule minimum stays 169.070 bits. The response offsets add no proof bytes. The steps below are not proved:

- **U1.** H_off realized as a clone-squeeze of the transcript sponge (soundness.md G1). The proof here covers H_off as a domain-separated auxiliary oracle keyed by a digest of the absorbed messages, which is R6.
- **U2.** The numeric Q_max. Neither the paper nor the code fixes one, so S2 and S3 of Definition 9.2 cannot be checked against a published value. Section 4 gives the exact trade-off and a recommended cap.
- **U3.** Realization (b) of the A-row target needs one property: in the fused relation sum-check (125), only the A row and the fold row put weight on plane-0 response cells. I argue this from the code reading in Section 1.3; I did not check it against the paper's row list.
- **U4.** Quoted paper results are not re-proved: Lemma 6.4, Proposition 6.5, Lemma 7.3, Theorem 7.4, Lemmas 10.23 and 10.28, Corollaries 10.25, 10.26 and 10.35, Proposition 10.29, Theorems 10.17, 10.31, 10.40, 10.45, 10.46 and 10.52, Proposition 10.44, Theorem 11.2 and Corollary 11.3. For each one, the hypotheses that the edit touches are checked below.
- **U5.** Completeness for adaptive requests (soundness.md F3). It is outside the standard definitions. Section 5.7 proves the collision bound it needs.
- **U6.** Nothing is implemented. Verifier costs are counted, not measured, and 73,822 bytes is the planner's estimate.
- **U7.** Two inputs are cited from completeness.md Section 2.6 and not re-derived: 2^19 hashes per proof-of-work search and the 498 once-only sites. Their source, ledger.md, is not in the archive.

Labels: **[proved here]**, **[quoted from paper]** (with the line or equation), **[argued]**, **[not proved]**. Paper line numbers refer to `refs/akita.txt`. Code references are to `/tmp/akita-w2/akita` at 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719 under `crates/`.

Scripts, all run with `python3 -I`, exit 0, and their logs are under `offset/soundness-fprime/`:

- `sis_fprime.py` / `.log` covers the MSIS radii and keys, the lift bounds, the verifier cost and the honest query counts. Every published value is asserted.
- `rows_check.py` / `.log` runs a toy ring (q = 12289, d = 16, b = b⋆ = 8, δ_f = 2). It checks the F' rows, the sibling extraction, the envelopes, the shifted-limb norm, the realization (b) identity and four attacks (24 checks).
- `qmax.py` / `.log` gives honest H_FS query counts against Q_max for N root phases.
- `planner/{fixed,cstar_plan,published}.tsv` are regenerated planner probe outputs. `cstar_plan.tsv` is `env W2_CAPMUL_4=1.02 W2_CAPMUL_5=4 W2_CAPMUL_T=1.3 w2_probe plan canonical`. After the caps are masked, its level rows are byte-identical to `published.tsv`.

## 0. The edit in one paragraph

F' is variant Q (soundness.md Section 1, with R1 to R4) plus response offsets o^(h) at the evaluation-trace folds h = 2, 3, 4, 5 (completeness.md 2.5).

- **Offset.** For each fold-h attempt, o^(h) ∈ W_h^{N_A} is derived from that attempt's fold-challenge key.
- **Windows.** W_2 = [−136, 119], W_3 = [−16, 15], W_4 = W_5 = [−32, 31].
- **Commitment.** The prover commits the digits ŷ of y := z + o, not the digits of z.
- **Verifier.** Every row and the norm check read the integer response z := G_{b_z} ŷ − o.

T (clear text), L0 and L1 (coefficient packing, (127) at line 3714) carry no response offset.

| level | method (127) | A route (planner) | b_z, δ_f | window | B_o = max\|o\| | N_A = m_A·d_A | Δ_f (78) |
|---|---|---|---|---|---|---:|---:|
| L2 | ET, quotient-free | ℓ∞, η 507,780 | 16, 3 | [−136, 119] | 136 | 131,072 | 4,095 |
| L3 | ET, quotient-free | ℓ∞, η 126,852 | 32, 2 | [−16, 15] | 16 | 65,536 | 1,023 |
| L4 | ET, quotient-free | ℓ2, cap 791,546,721 | 64, 2 | [−32, 31] | 32 | 32,768 | 4,095 |
| L5 | ET, quotient-free | ℓ2, cap 5,829,133,468 | 64, 2 | [−32, 31] | 32 | 16,384 | 4,095 |
| T | clear text | ℓ2, cap 1,475,955,481 | — | none | — | — | — |

Source: `planner/cstar_plan.tsv` (fold=base2^k×δ, A_route, A_width·d_a). Inner δ_commit = 1 at L2 to L5 (`inner=base2^k x1`), so G_{b_g,M_g} = I in (103).

## 1. F' rows as edits to the paper's equations (Task 1)

### 1.1 Fold-evaluation row (103) and inner-consistency row (104) [proved here]

Paper (103) (line 3319) and (104) (line 3329) at an ET level read Σ_{c,i} c_{g,c,i} e_{g,c,i} = a_gᵀ G_{b_g,M_g} z_g and Σ_{c,i} c^A_{g,c,i} t_{g,c,i} = A_g z_g. Variant Q (soundness.md 1.3) replaces e_i by e⋆_i := G ê_i − u^e_i and t_i by t⋆_i := G t̂_i − u^t_i. F' then replaces z by G_{b_z} ŷ − o:

```
(103^F')  Σ_i c_i (G ê_i − u^e_i) = aᵀ (G_{b_z} ŷ − o)               in R_{q,d_A}
(104^F')  Σ_i c^A_i (G t̂_i − u^t_i) = A (G_{b_z} ŷ − o)              in R_{q,d_A}^{n_A}
```

The left sides are Q's. Moving the public terms gives aᵀ G ŷ = Σ_i c_i e⋆_i + aᵀ o and A G ŷ = Σ_i c^A_i t⋆_i + A o. Honest correctness holds because G ŷ = y = z + o exactly over Z: the prover decomposes y with no dropped carry (R8). The toy check is `honest A row (104^F')` and `honest fold row (103^F')`.

**At α (quotient-free route, (110) line 3378, (117) to (120) lines 3491 to 3526).** The residual Y_r(α) of row r gains −(A o)_r(α) for the A rows and −(aᵀ o)(α) for the fold row. Each is reduced mod X^d + 1 before evaluation. By Lemma 7.3 (line 3506) [quoted]:

(A o)_r(α) = Σ_j Σ_k o_{j,k} κ_{A_{r,j},α}(k),

with κ from (117). The toy check `(120^F')` confirms this. The unreduced product A(α)·o(α) differs (`A8-type hazard`). k_ring = d is unchanged because the term is a public reduced constant, so Theorem 7.4 (line 3551) applies verbatim [quoted, hypotheses unchanged: the outgoing witness and every additive target are fixed before α].

This is the first point where F' departs from Q. Q's claim that "no offset multiplies a setup entry" (soundness.md 1.3, last line) is false for the target A o. The two realizations differ in how they handle it.

- **Realization (a), explicit target.** The verifier computes Σ_r τ_r (A o)_r(α) directly. This takes one pass over A per level: n_A·m_A·d_A E×K multiply-accumulates (macs), plus kernel evaluations. That is 1.20 to 1.43 times the level's setup scan (`sis_fprime.log`).
- **Realization (b), shifted witness. Recommended.** Let ū be the vector on the Boolean witness domain with ū(π(u,0)) = o_u at plane-0 response cells and 0 elsewhere. Run the relation part of the fused sum-check (125) (line 3603) on m_τ(x)·(w̃(x) − ũ(x)) in place of m_τ(x)·w̃(x), with the RHS unchanged. At the final point r_2, the verifier needs m_τ(r_2), which the setup scan (126) (line 3628) already computes, the opened w̃(r_2), and ũ(r_2). It computes ũ(r_2) in N_A E×K macs, because ū is supported on a sub-cube of fixed plane index a = 0, so eq(r_2, ·) factorizes. The identity is Σ_x m(x) ū(x) = Σ_r τ_r (A o)_r(α) + τ_fold (aᵀo)(α). The toy check `realization (b)` confirms it.
  - The summand degree in each variable is unchanged, so (d_{h,s}, m_{h,s}) in (189) are unchanged.
  - σ_S and Stage 3 are unchanged, so offloaded setup scans and a constant-root verifier keep working.
  - The hypothesis (U3) is that no other row of (125) puts weight on plane-0 response cells. In the code, A-row recomposition weights are −(1, b, …) on the ẑ digit planes (types `setup_index_weight.rs:289-298, 408-418`). The A rows' RHS is 0 today (types `proof/relation.rs:200-235`). B and D rows read t̂ and ê, not ẑ. [argued]

### 1.2 Norm check (81) to (93), certifying the true ‖z_h‖² [proved here]

This applies at L4 and L5, which are the ℓ2 routes. Paper (81) (line 3018) defines z_u^Z := Σ_a b^a w(π(u,a)), and (83) requires E_int = E_resp ≤ S_max. F' edits five equations:

```
(81^F')  z_u^Z := Σ_{a<δ_f} b^a w^(h+1)(π(u,a)) − o_u
(83^F')  E_int^F'(ŷ) := Σ_u (z_u^Z)² = E_resp ≤ S_max   (S_max = the C* cap)
(86^F')  p'_{t,a,a'} := Σ_{u∈I_t} z'_a(u) z'_{a'}(u),  z'_0 := z_0 − o,  z'_a := z_a (a ≥ 1)
(87^F')  |I_t| B'_a B'_{a'} < q/2,  B'_0 := max_{d∈A_{b⋆}, o∈W} |d − o| = 63,  B'_1 := B_dig,1 = 32
(88^F')  E_resp = Σ_t ( Σ_a b^{2a} p̄'_{t,a,a} + 2 Σ_{a<a'} b^{a+a'} p̄'_{t,a,a'} )
```

- **Lemma 6.4' (unique lifting).** The paper's proof (Appendix D.1) uses only two facts: each limb value is an integer bounded by its B, and (87) holds. Both hold for the shifted limb z'_0 with B'_0 = 63, because ŷ_0 ∈ [−32, 31] is certified by (80) and o ∈ [−32, 31] is public. So p̄' is the integer inner product.
- **Proposition 6.5'.** Σ_a b^a z'_a(u) = Σ_a b^a z_a(u) − o_u = z_u^Z. Expanding (z_u^Z)² by bilinearity gives (88^F'), so the reconstruction equals E_int^F' over Z. The toy check runs 2,000 random adversarial digit and offset draws plus the extreme corner (`Prop 6.5'`).
- **Limb layout.** The planes are the code's: ẑ is stored as δ_f consecutive [i8; 128] planes, LSB first, at index z_start + row·δ·128 + a·128 + coeff. The sources are `relation_range_image.rs:185-190, 238-246`, cpu-backend `opaque/fold.rs:228-266` and params `witness.rs:317-358`. Plane 0 is the shifted limb, and the number of pair claims N_pair is unchanged.
- **Virtual evaluations.** Wherever the fused range/norm leaf (line 3104 onward) evaluates z̃_0 at its point r_v, it uses z̃_0(r_v) − õ(r_v). The verifier computes õ(r_v) in N_A E×K macs. The proof carries the same number of virtual evaluations.
- **Lift bound against q (sis_fprime.log).** These are the values at block_len = 4,096:

  | pair | bound | log2 | vs q/2 = 2,147,483,598 |
  |---|---:|---:|---|
  | (0,0) shifted | 16,257,024 | 23.95 | below |
  | (0,1) shifted | 8,257,536 | 22.98 | below |
  | (1,1) | 4,194,304 | 22.00 | below |

  The largest block for the shifted limb is ⌊(q/2 − 1)/63²⌋ = 541,064, against 2,097,151 for the code's unshifted limb.
- **Direct route.** It is admissible only if U_dir' := N_A(Σ_a b^a B_dig,a + B_o)² < q and S_max < q. This fails at L4 and L5, so both stay on LimbGram, as published. At L5 the C\* cap exceeds q (5,829,133,468 > 4,294,967,197). That is allowed on LimbGram, where E_resp is a u128 and (88) is reconstructed in checked i128 (`relation_range_image.rs:314-377`). Lemma 6.3's S_max < q applies only to the direct route.
- **Code edits needed (R7).** The verifier's per-claim magnitude check |p̄| ≤ block_len·(b/2)² (verifier `stages/physical_l2_norm.rs:182-197`) must become block_len·B'_a·B'_{a'}. Otherwise honest F' proofs are rejected: honest p'_{t,0,0} can reach 16,257,024 against the current 4,194,304. The toy check `H1` rejects 205 of 400 runs on z ≡ 3 mod b. block_len must also be derived from B'_0.

### 1.3 Range check (80) on y_h [proved here]

(80) (line 2910) is unchanged. It checks every committed digit plane of w^(h+1) against the alphabet A_{b⋆} = {−b⋆/2, …, b⋆/2 − 1}. One alphabet applies to all of w^(h+1) (verifier `stages/ring_switch.rs:235-237`, `stages/stage1.rs:226-228`, params `layout/digit_range.rs:145-154`). The digits are now those of y. In-alphabet digits recompose to y ∈ [−β_lo, β_hi], which is [−2080, 2015] at L4 and L5, with no verifier test on y beyond (80).

"Range test on y" is therefore a prover-side admission test (R8). The prover must decompose y, not z. If the admission tested z and the decomposition dropped the final carry (cpu-backend `opaque/witness_build/finalize.rs:769-790`), a y outside the interval would be committed with wrong digits, and the honest proof would fail its rows. The toy check `H2` shows z = 26 admitted, y = 29 out of range, and the recomposition giving −35. This is a completeness hazard; soundness is unaffected because the verifier reads only digits.

### 1.4 Offset key and order (R6) [proved here from code order]

The verifier order at a fold attempt is:

1. absorb the attempt nonce (types `transcript_grinding/replay.rs:589-592`);
2. absorb the proof-of-work nonce, then squeeze 8 check bytes (`replay.rs:570-576`);
3. squeeze one challenge message per group, with no absorb (verifier `fold/challenges.rs:24-38`);
4. absorb C_{W,h} (verifier `fold/mod.rs:275-282`).

The prover clones the post-proof-of-work sponge per attempt (transcript `proof_stream.rs:990-1000`) and computes C_{W,h} only after acceptance (prover `prove/fold/mod.rs:545-560`).

R6 fixes how the offset is derived: o^(h) := H_off(dig(absorbed messages through step 2), tag), where the tag is (schedule digest, h, fold, coordinate) and H_off is a domain-separated aux oracle. This is the realization that soundness.md 1.1 recommends. The key is the fold-challenge key of Lemma 10.14 (message keys are the absorbed messages, line 4724 onward) with a different tag. So o^(h) is fixed before the fold challenge is read, before C_{W,h}, and before α, and it is never sent.

### 1.5 Verifier extra work and proof bytes [proved here, counts; not measured]

| item | per verification |
|---|---|
| response-offset coordinates drawn | 245,760 (L2 131,072, L3 65,536, L4 32,768, L5 16,384) |
| XOF bytes (32-bit words) | 983,040 |
| realization (b) E×K macs (ũ(r_2) at L2 to L5, õ(r_v) at L4 and L5) | 294,912 = 0.036 of the total setup scan 8,093,696 (0.10 to 0.29 per level) |
| realization (a) E×K macs | 2,736,128 = 0.338 of the total scan (1.20 to 1.43 per level) |
| Q's offsets, for reference (soundness/cost.log) | 619,520 draws, 945,280 macs; F' total 865,280 draws |
| extra proof elements | 0 bytes. The offsets are recomputed, the shifted limbs keep N_pair, the virtual evaluations stay the same count, and the E_resp width is set by S_max, which the planner already prices in C\*. |
| total proof (planner) | 73,822 bytes = 73,231 + 591 (C\* caps). The 5,000-byte budget holds. |

## 2. Soundness of F' (Task 2)

### 2.1 Which extracted norms change [proved here]

Only the response read by the rows changes, from G ẑ to G ŷ − o. The extractor uses that response in exactly two ways.

- **Response differences between siblings,** r := z^(q,1) − z^(q,0) = ι(c̄)s. These appear in Lemma 10.23 (174) to (177) (lines 5174 to 5198), Definition 10.22(i) and Theorem 10.31 (β̄∞ = Δ_f^cert, line 5466). They feed the ℓ∞ A instances 4ωΔ_f (Corollary 10.35, last paragraph, line 5609).
- **Single responses,** ‖z‖_2 ≤ Z_2 = √S_max. These appear in Corollary 10.26 (179) (line 5269) and Corollary 10.35(ii) (η² = 64Γ²S_max, line 5597), and in the terminal (182) (line 5409; Proposition 10.29).

The single-response coefficient envelope (77), β_fold = (b⋆/2)(b^δ − 1)/(b − 1), would grow to β_fold + B_o. The toy check gives 39 = β_fold + b/2 − 1. No instance in I(sch) uses (77): the published ℓ∞ radii equal 4ωΔ_f exactly at L0 to L3 (`sis_fprime.log`, `match True`), and L4, L5 and T are ℓ2. So completeness.md 11.3's "β grows by b/2" moves no instance [proved here].

### 2.2 Lemma S (siblings share offsets) [proved here]

**Statement.** In every nested coordinate-wise fold family (Definition 10.30, line 5442), all children of one fold-h node read the same o^(h). The same holds for any two certificates with the same input at α (Proposition 10.44, line 6172).

**Proof.**

1. Definition 10.30(i) fixes "one transcript prefix ending immediately before this fold challenge". That prefix includes the attempt nonce and the proof-of-work nonce, which are steps 1 and 2 of 1.4. Remark 10.18 (line 4859) puts the work predicate and the challenge on one oracle answer.
2. The children differ only in answers of the challenge oracle at that key. By Lemma 10.2 and Theorem 10.17, the extractor reprograms only challenge streams, and aux = (z, O) is "drawn independently of the challenge oracle" and kept "in every rerun" (lines 4759 to 4764) [quoted].
3. Under R6, o^(h) = H_off(dig(prefix), tag), with H_off in O. So o^(h) is the same function value in every child. Two certificates with the same input at α contain the prefix through that key, so they read the same o^(h).

**Domain separation.** The case where H_off is a restriction of the same random oracle to a disjoint tagged domain: answers of a lazily sampled random oracle at distinct inputs are independent and uniform. So H|_{D_off} is independent of H|_{D_FS} and is a valid aux component. The paper uses this step for H_setup (lines 5816 to 5817) and for the digest oracles H_o (Lemma 10.47, line 6359) [quoted]. □

### 2.3 Every extraction step that compares two transcripts [proved here]

| step | paper | what is compared | offsets |
|---|---|---|---|
| E1 | Theorem 10.31 sibling subtraction | two children of one fold coordinate q | identical by Lemma S. c̄(G t̂_q − u^t_q) = A(G ŷ^1 − o) − A(G ŷ^0 − o) = A G(ŷ^1 − ŷ^0). Then s := c̄^{-1} G(ŷ^1 − ŷ^0) satisfies A s = t⋆_q and aᵀ s = e⋆_q. The t̂, ê, u^t and u^e are fixed before the fold challenge, so they are common. Toy checks: `siblings`, `extraction`. |
| E2 | Proposition 10.29 terminal subtraction (lines 5420 to 5430) | 1 + B_term children | T has no response offset. Unchanged. |
| E3 | Lemma 10.23 (174) to (177) | two weak openings of one fold instance | offsets never appear, because each weak opening carries r_i = ι(c̄_i)s_i, already offset-free by E1, and the lemma reads only ‖r_i‖. The two openings need not share an attempt nonce. |
| E4 | Corollary 10.25 (line 5244), call sites at lines 5359, 5369, 5431, 5458, 5472, 5513, 5903, 5919, 5946, 6166, 6173, 6250, 8732 | Src(ω), Src(ω′) | Src (line 5169) is "source blocks, inner-image digits, and B/F chain openings". No response offset enters it. |
| E5 | Proposition 10.44 checkpoint collision (line 6172) | two certificates, same input at α | same o by Lemma S. The test reads o and "no norm message". |
| E6 | Theorem 10.45 root binding (line 6248) | root occurrences | no offsets at the root (R1; h = 0 is packing). |
| E7 | Lemma 10.39 setup reference (lines 3902, 8732) | setup occurrences | the fp32_dense direct plan has no offloaded edge (`stage_bytes` root_stage3 = 0, recursive_stage3 = [0,0,0,0,0]). In the recursive schedules offloading is L0→L1 only, the packing levels. The L2 route forbids precommitted groups (`relation_range_image.rs:67-71`). |
| E8 | Theorem 11.2 (246) | chunk responses | chunking is only for "leading coefficient-packing folds" (Corollary 11.3, line 6943), which are h ∈ {0, 1} by (127). No response offset applies there. |
| E9 | Corollary 10.26 | single responses | no comparison of offsets. Each ‖G ŷ − o‖² ≤ S_max is certified by 1.2. |

**Counterfactual, which is why R6 is needed.** If o were keyed after the fold challenge, even before α (for example after the C_{W,h} absorb, which differs between children), E1 would give ι(c̄)s = G(ŷ^1 − ŷ^0) − (o^1 − o^0). Its envelope is Δ_f + |W| − 1; the toy check gives 70 = 63 + 7.

- The ℓ∞ radii become 539,400 at L2 and 130,696 at L3, not the planner's 507,780 and 126,852.
- The published instances would not contain the extracted collision. The bits of those cells were not computed.
- The ℓ2 routes would still be sound (E9).

### 2.4 Weak binding, one-fold extraction and MSIS norms under F' [proved here, from E1 to E9]

**Restated with the new parameters.**

- **Definition 10.22(i).** ‖ι(c̄)s‖_∞ ≤ β̄∞ = Δ_f^cert from (78), unchanged. On ℓ2 routes, ‖ι(c̄)s‖_2 ≤ 2√S_max, using the C\* caps.
- **Lemma 10.23 (176).** ‖z_A‖_∞ ≤ 2κ̄_1Δ_f ≤ 4ωΔ_f, unchanged.
- **Lemma 10.23 (177) and Corollary 10.26 (179).** ‖z_A‖_2² ≤ 64Γ²S_max, where S_max is now the C\* cap.
- **Theorem 10.31.** It returns (i) a weak opening satisfying Q's primed rows, or (ii) a kernel vector of a matrix view in I(sch). The theorem's own remark, "does not require challenges sampled after the folding vector to agree", is what lets the offsets sit at the challenge key and the norm messages sit later.

**Coefficient-route A instances (η = 4ωΔ_f, ω = 31).** These are identical to the published ones.

| level | Δ_f | η (F') | published | mismatched offsets (not allowed) | single response 8κ_1Z∞ (not used) |
|---|---:|---:|---:|---:|---:|
| L0 | 262,143 | 53,477,172 | 53,477,172 | (no offset) | 61,116,768 |
| L1 | 4,095 | 507,780 | 507,780 | (no offset) | 541,632 |
| L2 | 4,095 | 507,780 | 507,780 | 539,400 | 571,144 |
| L3 | 1,023 | 126,852 | 126,852 | 130,696 | 134,664 |

**Euclidean-route A instances (η² = 64Γ²S_max, Γ = 13).** The keys are re-derived; the bits are the planner's.

| instance | cap | η² | log2 | key | bits (planner) | largest cap for the key |
|---|---:|---:|---:|---|---|---:|
| L4 published | 776,026,197 | 8,393,499,346,752 | 42.932 | 2^43 | 173.840 (rank 7, width 256) | 813,248,245 |
| L4 C\* | 791,546,721 | 8,561,369,334,336 | 42.961 | 2^43 | 173.840 | 813,248,245 (+2.74%) |
| L5 published | 1,457,283,367 | 15,761,976,897,472 | 43.842 | 2^44 | 195.835 (rank 8, width 128) | 1,626,496,490 |
| L5 C\* | 5,829,133,468 | 63,047,907,589,888 | 45.842 | 2^46 | 173.575 (rank 8, width 128) | 6,505,985,963 (+11.6%) |
| T published | 1,135,350,370 | 12,279,949,601,920 | 43.481 | 2^44 | 195.835 | 1,626,496,490 |
| T C\* | 1,475,955,481 | 15,963,934,482,496 | 43.860 | 2^44 | 195.835 | 1,626,496,490 (+10.2%) |

The schedule minimum is 169.070 in both, at the root fold's final group A. These match the planner figures in the brief: L4 173.840, L5 173.575, T 195.835, min 169.070.

### 2.5 Interactive error (189), (194) [proved here]

Each term of ε_h in (189) (line 5713) is unchanged.

- **ε_cw,h.** |C^acc| is not shrunk (line 4338).
- **k_ring,h.** It stays d. The offset target is a reduced constant (1.1).
- **⌈log n_h⌉ and µ′_h.** Unchanged.
- **Sum-check degrees d_{h,s} and m_{h,s}.** Realization (b) multiplies m_τ by w̃ − ũ, which has the same degree as w̃.
- **N^norm_h = N_pair + δ_f.** Unchanged, because the shifted limbs replace limbs one for one.
- **β_h.** Unchanged.

ε_term (183) and ε_batch are unchanged. Lemma 10.42 (line 5995) [quoted] needs exact integer norms for a fixed successor source and prefix. Under F', the claims p' are determined by the source and by o, which the prefix fixes. Their lifts are unique by (87^F'), so the bad set stays empty. Hence ε_int(sch_F') = ε_int(sch) as an expression and in value (194).

### 2.6 Knowledge error [proved here relative to Theorem 10.46 quoted]

| | knowledge error |
|---|---|
| paper (210) (line 6294) | (Q + 1) ε_int(sch) + Δ_setup + Σ_{I∈I(sch)} Adv_I(B_I) |
| F' | (Q + 1) ε_int(sch) + Δ_setup + Σ_{I∈I(sch_F')} Adv_I(B_I) |

The two are identical in form. ε_int and Δ_setup are equal. Q counts only H_FS queries, and H_off is aux.

I(sch_F') differs from I(sch) only through the C\* caps. L5 moves from key 2^44 (195.835 bits) to 2^46 (173.575 bits). L4 and T keep their keys. With the published caps, I(sch_F') = I(sch) exactly: the response offsets alone change nothing. Lemma 10.20's B_I now also samples H_off lazily, at polynomial extra cost [argued as in soundness.md 3.11; no new reduction step].

## 3. Caps alone (Task 3) [proved here]

- **Instances that read the caps.** Only the three ℓ2 A instances read S_max: L4 (instance 28), L5 (31) and T (34) in `pricing/security_published.txt`. The coefficient-route instances are identical between published and C\* (asserted in `sis_fprime.log`). The schedule minimum stays 169.070.
- **ε_int.** It does not read caps; (189) contains no S_max.
- **Lift bounds (87).** They read digit alphabets and block length, not S_max. Under F', (87^F') holds with a 2^7.0 margin.
- **Digit depth and intervals.** These are planner outputs. After the caps are masked, the level rows of `cstar_plan.tsv` and `published.tsv` are byte-identical (same md5), so fold=base2^6×2, interval [−2080, 2015], ranks and widths are unchanged.
- **E_resp encoding.** The C\* cap at L5 is above q. This is admissible only on LimbGram (1.2), which the plan uses.
- **Terminal Rice payload.** The ≤ 24,576-byte limit and the i16 fit (`terminal/direct.rs:305-309`) are verifier acceptance tests on the clear z_T. Soundness never uses them: Proposition 10.29 reads the cap and the alphabet only. They affect completeness only, and the referee's check found z_payload_bytes = 24,576 in all 17 runs.
- **×1.02 at L4.** It stays inside the 2^43 key, with a 2.74% margin.

## 4. Policy P, honest probes and Q_max (Task 4, and the coordinator's question)

**Where the honest count enters [proved here from the paper].** (210) is stated in the adversary's query count Q (Theorem 10.46, line 6287). The honest prover's probes enter only through two conditions of Definition 9.2:

- **S2 (line 4011):** "the worst-case honest H_FS query count … including all allowed nonce probes, is at most Q_max";
- **S3 (line 4013, (195)):** (Q_max + 1) ε_int ≤ 2^−λFS.

Lines 4335 to 4339 add that the honest grind must fit within Q_max and that |C^acc| may not also be shrunk for it. Line 1889 requires the digest to bind N_try,h and the deterministic retry rule. A restart policy is such a rule, so R4 must bind it (R10). Policy P does not change |C^acc| or any term of ε_int.

**Q_max is not fixed anywhere [proved by search].**

- **Paper.** Q_max appears only symbolically, at lines 1885 to 1886, 4011 to 4013, 4115, 4137, 4161, 5801 to 5820, 6285 to 6330, 6417 to 6429 and 6484 to 6544. Table 14 (line 10867) states only "128-bit classical-ROM transcript target".
- **Code.** There is no Q_max. TRANSCRIPT_SECURITY_BITS = 128 is a per-hash-call target: "the least proof-of-work target that gives a challenge with loss_factor at most 2^-128 per hash call" (params `transcript_grinding/challenge_order.rs:94-96`). TRANSCRIPT_GRINDING_QUERY_LIMIT = u32::MAX bounds the verifier's expanded logical queries of one plan (`transcript_grinding.rs:33-37, 857-861`), and it counts a fold-response site once (`fold_response`, multiplicity 1). Neither is Q_max in the sense of Definition 9.2. The policy bytes bind FOLD_RESPONSE_ATTEMPTS = 4096 (`transcript_grinding.rs:41-55`), not a query budget.

**Structural fact for fp32 [proved here, (215)].** log2|E| = 4 log2(2^32 − 99) = 127.999999867. (189) contains terms c/|E| with c ≥ 1, so (215) gives λ_eff < 128 − log2(Q_max + 1) for every Q_max ≥ 1. The 128-bit transcript target of Table 14 therefore cannot come from (195) at any Q_max. It is the per-query proof-of-work accounting of Section 10.1, in which "the stated bounds take no credit for proof-of-work" (line 4201). Within (195), S2 costs log2(Q_max + 1) bits of λ_eff whatever policy is used.

**Honest counts [proved here, given U7; `qmax.log`].** For N root phases:

- PoW searches: N·(1 + 6·4,096 + 498) = 25,075·N.
- Hash evaluations: at most 2^19 per search.
- Challenge-group queries: at most 1,411,072·N. This uses blocks from `cstar_plan.tsv` and k_g = 1 at L1 to T [argued].
- Per-phase plan queries: E_plan·N, with E_plan ≤ 2^16 [argued]. The code only guarantees E_plan < 2^32, which adds at most 0.41 bits.

The sequential first-admitted prover makes at most 2^33.833 queries.

| N | fold attempts | PoW searches | log2 H(N) | bits over sequential | allowance π_max with (P+π)^N ≤ 2^−128 |
|---:|---:|---:|---:|---:|---:|
| 1 | 24,577 | 25,075 | 33.614 | −0.22 | < 0 |
| 95 | 2,334,815 | 2,382,125 | 40.184 | 6.35 | 0.00221 |
| 128 | 3,145,856 | 3,209,600 | 40.614 | 6.78 | 0.10921 |
| 256 | 6,291,712 | 6,419,200 | 41.614 | 7.78 | 0.31631 |
| 512 | 12,583,424 | 12,838,400 | 42.614 | 8.78 | 0.45010 |
| 4,096 (completeness.md P) | 100,667,392 | 102,707,200 | 45.614 | 11.78 | 0.58778 |

**Admissibility [proved here].** S2 holds if and only if Q_max ≥ H(N). The largest N admissible for a given Q_max:

| Q_max | largest N |
|---|---:|
| sequential worst case, 2^33.83 (the smallest Q_max the published prover satisfies) | 1, so P cannot restart at all |
| 2^40 | 83 |
| 2^42 | 334 |
| 2^48 | 21,408 |
| 2^64 | unbounded in practice |

At 2^40, N = 83 is below the 95 that completeness needs even with π = 0. Recording Q_max ≥ H(N) restores S2 at a cost of log2(H(N)/H_seq) bits of λ_eff in (214). So whether F' under P is admissible "with the published (λFS, Q_max)" cannot be decided, because no such pair is published (U2). completeness.md line 143 ("Backtracking … does not affect soundness") is right about (210) and silent about S2, as the referee says.

**Recommended cap: N = 256 root phases (L0 nonces 0 to 255).**

- **Load.** 6,291,712 fold attempts, 6,419,200 PoW searches, and at most 2^41.61 hash evaluations (2^42.02 under the code-only E_plan bound). That is 7.78 bits over the sequential prover, against 11.78 for N = 4,096.
- **Completeness.** The bound of completeness.md Theorem 4.1 survives with (P + π)^256 ≤ 2^−128 for π ≤ 0.31631. That is about 3.2 times the H_R estimate π ≈ 0.10 (completeness.md line 38, inferred). ε_pow falls to 6,419,200·e^−128 = 2^−162.05, so the total stays below 2^−121.42, dominated by ε_Z = 2^−121.445.
- **Why not N = 128.** Its allowance, 0.10921, is only 0.009 above the unproved estimate. If H_R is proved with π ≤ 0.109, N = 128 is enough (+6.78 bits). With π = 0, N = 95.
- **Schedule changes.** The schedule must record Q_max ≥ 2^41.62 and bind N into the digest (R10).

## 5. Sections of soundness.md labelled argued, redone for F' (Task 5)

### 5.1 Terminal: Lemma 10.28 and Proposition 10.29 [proved here, relative to the quoted proofs]

I checked the proof of Proposition 10.29 (lines 5384 to 5437) step by step under F'.

1. **Pre-challenge state.** The t state, the tensor output and the clear partials (e_i) are fixed before the terminal fold challenges. This is unchanged: T has no response offset.
2. **Subtraction.** s⋆_i = (Δc_i)^{-1}(z^(i,1) − z^(i,0)), with A_term s⋆_i = t_i and e_i = a_termᵀ G s⋆_i. This is unchanged: the terminal rows have no offset term. Variant Q sends T's images in the clear and decomposes nothing (soundness.md 3.8).
3. **Collision.** The bound is (182) with S_max,term equal to the C\* T cap. The key stays 2^44 and the bits 195.835.
4. **Digit and norm predicates.** The extracted blocks of w^(6) = S_T hold the digits of y_5. The certified alphabet of S_T is unchanged (1.3), so the predicates the extractor "checks directly" are the published ones.
5. **Lemma 10.28.** It concerns ṽ, which is not decomposed. It is unchanged.

The L5 rows that consume the extracted w^(6) are handled at L5 by E1. G6 of soundness.md is closed for F'.

### 5.2 Checkpoints: Proposition 10.44 [proved here, given R2 and R6]

- **Certificates (line 6146).** A certificate is the transcript through the message before the fold challenge plus a weak opening. It contains the H_off key of 1.4.
- **Checkpoint test at α (lines 6170 to 6172).** The test is "the exact branch relation … including the integer response bound (iii); it reads no norm message". Under F', the branch relation reads o^(h). That is aux evaluated at a key inside the certificate's prefix, so Remark 10.43 (line 6076) holds: the tables are determined by the source, the prefix and aux.
- **Collision step.** Two certificates with the same input at α read the same o (Lemma S), so "the same successor payload" holds. A source disagreement gives Corollary 10.25's kernel vector, as before.
- **Clone-squeeze.** Under this realization, a checkpoint retry could resample the offset stream, which is soundness.md's warning. R6 excludes that realization (U1).

### 5.3 Root binding (Theorem 10.45) and setup offloading [proved here for fp32_dense direct; argued for recursive schedules]

- **Root.** The root and L0/L1 carry no response offset ((127); R1 for Q's). Theorem 10.45's binding step (line 6248) compares root first messages, which are unchanged.
- **Offloading.** The direct plan has no offloaded edge (E7).
- **Recursive schedules.** Offloading is L0→L1 only, a packing level with no response offset. Realization (b) leaves σ_S and Stage 3 unchanged, so Lemmas 9.1 and 10.39 apply verbatim. Their costs were not computed (soundness.md G10).

### 5.4 Fiat–Shamir: Theorem 10.46, Lemmas 10.47 and 10.20, Theorem 10.17 [proved here relative to Theorem 10.17 quoted; U1 open]

- **Theorem 10.17.** Its aux clause (lines 4759 to 4767) is the only hypothesis the edit touches. Lemma S's domain-separation step shows H_off qualifies.
- **Stage encoding.** Offsets are never absorbed, so the message keys, stage encoding and challenge streams are the paper's. The address sum (211) (line 6299) ranges over challenge addresses, and H_off addresses are not among them.
- **Budget step.** Theorem 10.46's budget step, (Q + 1)ε_int ≤ (Q_max + 1)ε_int ≤ 2^−λFS (line 6330), needs S3 for the recorded Q_max (Section 4).
- **Lemma 10.47.** It is unchanged.

### 5.5 Schedule families: Remark 10.19 and Theorem 10.52 [proved here given R4 and R10]

- **Remark 10.19 (line 4868).** The structure is selected by the first message, the digest.
- **Theorem 10.52 (lines 6521 to 6561).** It needs every member admissible and distinct members to have distinct digests. Two members that differ only in offset profile, windows, sampling map, caps or retry rule are different relations, and R4/R10 gives them different digests.
- **Common profile.** The common (λFS, Q_max) profile (line 6484) must cover the largest honest count among the members, so S2 is a family-level constraint.
- **Name clash.** The paper's "public policy P" of Theorem 10.52 is the size-selection policy, not completeness.md's retry policy P.

### 5.6 Chunked openings: Section 11 [proved here]

- **F'.** Chunking applies only to leading coefficient-packing folds (Corollary 11.3, line 6943), which are h ∈ {0, 1} by (127). Response offsets live at h ≥ 2, so the F' part is vacuous.
- **Q's offsets.** Theorem 11.2's proof applies "the same subtraction in the aggregate A and fold-evaluation rows" to recover "the ordinary inner commitment and partial-evaluation relations" (lines 6934 to 6936). Chunking splits only the response, (241). The left sides Σ_i c_i t_i and Σ_i c_i e_i are the unchunked ones, so replacing t and e by t⋆ and e⋆ is the same substitution as E1. (244) is unchanged because offsets never enter (246).
- G4 is closed under this reading of (227) to (231). The aggregate rows themselves were not re-typed term by term.

### 5.7 Adaptive requests [soundness proved here; completeness F3 not proved]

- **Soundness.** Definition 3.7 (line 1691) already lets P\* choose (cm, r, v) adaptively. Theorem 10.46 is stated in that experiment, and Lemma S holds for every fixed H_off. So F' adds no adaptivity loss.
- **Completeness (F3).** The collision bound it needs: a chooser makes Q_off H_off queries before fixing ρ, and every response-offset key at h ≥ 2 contains an E-valued H_FS answer drawn after ρ, for example level 0's α [argued from the transcript order]. Then Pr[some earlier query hits a key used later] ≤ Q_off·2^−127.99 [proved here: the queries are fixed before the answer is drawn, followed by a union bound]. Turning this into a completeness theorem for adversarial requests is outside the standard definition [not proved].

### 5.8 Code-level facts (soundness.md G3) [checked by reading code, not executed]

1. **Digit layouts.**
   - ẑ: δ_f consecutive [i8; 128] planes, LSB first (cpu-backend `opaque/fold.rs:228-266`, params `witness.rs:317-358`).
   - ê and t̂: index ((sem·S + sub)·δ + digit)·D_role + coeff (params `witness.rs:1053-1107`), with S = 1 at L2 to L5.
   - P1 and P2 hold.
2. **Residual form.** The κ recurrence in algebra `ring/residue.rs:91-121, 187-193` matches (117) and (118). The claim is Σ eq(τ_1, r) Y_r(α) with Y_r(α) = Σ_k h_r[k]α^k (types `proof/relation.rs:646-720`). The verifier evaluates the setup side through the structured residue kernel and never forms κ_{c_i,α} (verifier `setup_contribution/structured_reduced.rs:15-51, 195-229`). This is why realization (a) would need a new pass over A, and (b) does not.
3. **Order.** The nonce precedes the commitment absorb, as 1.4 shows. At L5, the t prefix and digest are absorbed at verifier `fold/mod.rs:284-311`.

## 6. Attacks on the response offsets and the shifted norm check (Task 6)

1. **Grinding nonces for a favourable o.** P\* probes attempt and PoW nonces until o^(h) suits a false y.
   - *Blocked [proved here].* The extraction argument holds for every fixed H_off function (Lemma S; Theorem 10.17 keeps aux). The offset needs no randomness for soundness. It is bounded by the sampling map (window W), and every probe is an H_FS query counted in Q (line 1886).
   - *Residual.* None. Free H_off queries buy nothing.
2. **Gap between the range test on y and the cap on z.** Range certifies digits of y, and the cap certifies ‖G ŷ − o‖².
   - (a) With the same o in rows and norm, the ℓ2 route reads exactly the certified quantity (E9). The ℓ∞ routes use only differences (E1), and the single-response envelope β_fold + B_o is used by no instance (2.1).
   - (b) If the norm used o′ ≠ o (for example a second derivation, or a per-chunk offset), the rows would read z with ‖z‖ ≤ √S_max + ‖o − o′‖, so the instance radius would be wrong. R5 forbids it.
   - (c) A cap on y instead of z is sound with radius (√S_max + √N_A·B_o)², but it inflates the honest energy by about N_A·E[o²] = 32,768·341.5 ≈ 1.1·10^7 at L4 (1.4% of the cap). That is a completeness cost.
3. **Lift overflow in (87).** If block_len were derived from the unshifted (b/2)², up to 2,097,151, then |I_t|·63² far exceeds q/2. P\* could then commit digits whose true claims p'_{t,0,0} wrap, so that E_rec = E_true − k·q passes the cap.
   - The toy check (q′ = 1031) gives E_rec = 7,707 = E_true − 3q′ with E_true = 10,800. The claims also pass the code's |p̄| ≤ block·(b/2)² test.
   - *Blocked at fp32* (block_len = 4,096, margin 2^7.0) *and by R7.*
4. **Mismatched sibling offsets in the extractor.** Keying o after the fold challenge (post-challenge squeeze, or after C_{W,h}) gives siblings different offsets.
   - The ℓ∞ radii grow to 539,400 at L2 and 130,696 at L3, outside the planner's instances (2.3). The ℓ2 routes are unaffected.
   - *Blocked by R6.* The toy check gives the envelope 70 = Δ_f + 7.
5. **Offsets at a setup-offloaded fold.**
   - (a) Placing a response offset at L0→L1 would put offset terms inside an offloaded setup-product check. (127) and R1 exclude it.
   - (b) At L2 and later, realization (a)'s target A o needs a pass over A, which is exactly what offloading and the structured setup kernel avoid. A verifier that skipped the target would accept a proof whose ring row is off by A o.
   - *Repair R9:* use realization (b).
6. **Late offset (after α).** If the verifier read an offset fixed after α, or one sent by the prover, P\* could solve the evaluated row at α for one offset coordinate while the ring row is false. The toy checks `late offset` show the evaluated row holding and the ring row false. *Blocked by R6:* the offset is keyed before the fold challenge and recomputed, never sent.
7. **Reduced versus unreduced target.** Using A(α)o(α) in place of (A o mod X^d + 1)(α) changes the residual (toy check `A8-type hazard`). It rejects honest proofs, which is a completeness bug. A forger gains nothing, because the unreduced value is public too. Realization (b) reduces automatically through the kernel weights in m_τ.
8. **Offset keyed without the nonce,** for example by level only.
   - *Soundness:* unaffected, since the offset is shared by all children and reruns.
   - *Completeness:* fails, because the offset is reused across attempts and root phases (completeness.md Lemma 5.2). This is not a soundness attack, and R6 keeps the nonce.
9. **E_resp above q on the direct route.** At L5 C\*, S_max exceeds q. A direct-route verifier would certify E_resp mod q only, so P\* could send E_resp − q.
   - *Blocked [proved here]:* the direct admissibility test max{U_dir', S_max} < q fails at L5, which forces LimbGram with exact integer reconstruction.
10. **Asymmetric window corner.** The shifted limb reaches |ŷ_0 − o| = 63 only at (ŷ_0, o) = (−32, 31) or (31, −32). Both lie inside (87^F'), and the toy check tests the extreme corner exactly (`Prop 6.5'`). No gain.

## 7. Repairs

- **R1 to R4.** As in soundness.md. R4 is extended by R10.
- **R5.** Use one offset vector o^(h) per fold attempt, read identically by the A row, the fold row, the norm limbs and the virtual evaluations.
- **R6.** Derive o^(h) as H_off(dig(absorbed messages through fold h's PoW nonce), tag), with H_off a domain-separated aux oracle. It is fixed before the fold challenge is read, before the C_{W,h} absorb and before α, and it is recomputed by the verifier and never sent.
- **R7.** In the shifted-limb norm check, set B'_0 = 63. Check (87^F') with B'_0, derive block_len from it (≤ 541,064), and change the verifier's per-claim bound to block_len·B'_a·B'_{a'}. Allow the direct route only if max{N_A(Σ_a b^a B_dig,a + B_o)², S_max} < q.
- **R8.** The prover admits on y, decomposes y, and asserts that no final carry is dropped. This is a completeness fix.
- **R9.** Realize the A-row and fold-row target by the shifted witness (realization (b)). This keeps σ_S and Stage 3 unchanged and costs 294,912 E×K macs per verification. It needs U3.
- **R10.** The digest binds the response-offset profile (levels, windows, sampling map), the C\* caps, the retry rule with its root-phase count N, and (λFS, Q_max) with Q_max ≥ H(N). The recommendation is N = 256 and Q_max ≥ 2^41.62 (Section 4).

## 8. Unproved steps

These are U1 to U7, listed under the verdict. Also outside the verdict, and not computed: the MSIS bits of the counterfactual ℓ∞ radii (539,400 and 130,696), which would need new planner cells. They matter only if R6 is violated.

## 9. Files

| path | content |
|---|---|
| `offset/soundness-fprime.md` | this note |
| `offset/soundness-fprime/sis_fprime.py`, `.log` | MSIS radii and keys with asserts against the published values, lift bounds, verifier cost, honest counts |
| `offset/soundness-fprime/rows_check.py`, `.log` | toy-ring checks of the rows, extraction, envelopes, shifted norm and attacks 3, 4, 6 and 7, plus H1 and H2 |
| `offset/soundness-fprime/qmax.py`, `.log` | S2 and Q_max trade-off and root-phase cap |
| `offset/soundness-fprime/planner/*.tsv` | regenerated planner probe outputs (fixed, C\*, published) |
