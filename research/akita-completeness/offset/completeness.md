# Completeness of the offset prover at the fp32 direct schedule

**Verdict: PROVED UNDER NAMED HYPOTHESES.** The two hypotheses are precise inequalities.

- **H_R.** π_3 + π_4 + π_5 ≤ 0.58777, where π_3, π_4 and π_5 are the single-attempt range and cap probabilities defined in Section 4.
- **H_F.** The field-challenge decoder fails with probability at most 2^-161 per message. At most 2^20 messages are decoded before the L0 loop, and at most 2^20 in each candidate chain.

Research note, 24 December 2026. It replaces the heuristic completeness of the Akita PCS (ePrint 2026/1983, premise (340) and Theorem 10.9) for the honest prover of a modified protocol. Soundness of the modification belongs to another note. Nothing here changes an implementation.

Labels.
- **proved** means proved in this note, or exact arithmetic in `completeness/chain.py`.
- **cited** means a named lemma in another file, used as stated there.
- **measured** means a run with a log. Planner outputs count as measured.
- **inferred** means read from code or derived without a full proof.
- **guess** is a guess.

## 1. Result

**Protocol.** Variant F' is variant Q of [soundness.md](soundness.md) Section 1 with repairs R1 to R4, plus public offsets on the integer responses z_2 to z_5 (Section 2.5). Variant Q already offsets every decomposed field value from w^(3) onward. Policy P restarts from the next L0 nonce whenever a later stage exhausts its 4,096 tries (Section 2.6). Its probe cap is 100,667,392 fold attempts.

**Configuration C\*.**
- Caps are L4 ×1.02 (791,546,721), L5 ×4 (5,829,133,468) and T ×1.3 (1,475,955,481).
- The planner estimates 73,822 bytes, 591 above the published 73,231 [measured, `completeness/planner/L4x1.02_L5x4_Tx1.3.tsv`].
- The response offsets cost 0 bytes, because the verifier recomputes them.
- The planner's SIS bits are 173.840 at L4, 173.575 at L5 and 195.835 at T. The schedule minimum stays 169.070, at folds 0 to 2 [measured].

**Theorem 4.1, at C\*.** For every admitted request,

Pr[the honest prover of F' under P aborts] ≤ (P + π_3 + π_4 + π_5)^4096 + 2^-158.05 + 2^-121.445 + 2^-141,

with P = 0.39080 [proved, except for the cited constants listed in Section 11]. Under H_R and H_F the bound is below 2^-121.42. The tensor-factor charge 94/q^4 dominates. Without it the bound is below 2^-127.99.

**How much room H_R has.** The evidence for H_R is sampled or measured, not proved.
- π_3 is about 0.08. range.md gives sampled-exact values of 0.076 to 0.080 for z+u on 8 inputs. The un-offset real prover measured at most 0.0793 per transcript.
- π_4 is about 0 (guess). No cap rejection occurred in 966,656 measured attempts.
- π_5 is at most 0.019 (sampled exact) and about 10^-4 (measured).

The sum is about 0.10, 5.9 times below the allowance 0.58777 (inferred).

**What changed from the paper.**
- Premise (340), that each low digit has mean square b²/12, is replaced by the Lean digit laws under fresh offsets.
- Theorem 10.9's per-stage rate 39/40 is replaced by a product over 4,096 independent candidate chains, each bounded by first moments.

## 2. Model

### 2.1 Schedule and tests

| Stage | Response coordinates | Admitted interval of the tested value | Masks per attempt | Other tests | Successor witness |
|---|---:|---|---|---|---|
| L0 | 5,242,880 | [−149796, 112347] | unfiltered | none | w^(1) = S_1 |
| L1 | 524,288 | [−2184, 1911] | unfiltered, 110 rows | none | w^(2) = S_2 |
| L2 | 131,072 | [−2184, 1911] | unfiltered, 30 rows | none | w^(3) = S_3 |
| L3 | 65,536 | [−528, 495] | unfiltered, 12 rows | none | w^(4) = S_4 |
| L4 | 32,768 | [−2080, 2015] | filtered, 8 rows | ‖z_4‖² ≤ cap_L4 | w^(5) = S_5 |
| L5 | 16,384 | [−2080, 2015] | filtered, 7 rows | ‖z_5‖² ≤ cap_L5 | w^(6) = S_T |
| T | 16,384 | none | filtered, 5 rows | 16-bit fit, ‖z_T‖² ≤ cap_T, Rice payload ≤ 24,576 bytes | none |

- q = 2^32 − 99, and the ring degree is 128.
- Each stage tries nonces 0 to 4,095. Each fold attempt absorbs its nonce, then runs its proof-of-work search, then draws its masks [cited, `ledger.md` line 102, for L0 to L5; `l5.md` section 2 for T].
- The rejection causes are R1 to R4 of the ledger [cited, `ledger.md` lines 59 to 66].

Archive paths are relative to `work/akita-l3-column-marginal/research/akita-completeness/` (archive B).

### 2.2 Oracles and request

- **Random oracles.** H_FS gives challenges and proof-of-work hashes. H_off gives offsets. They are independent uniformly random functions, and H_off sits in the auxiliary set (repair R2, [soundness.md](soundness.md) 1.1).
- **Keys.** Every oracle input encodes the full absorbed message prefix and a distinct tag. A proof-of-work input also encodes its counter. Inputs therefore never repeat within a run. This is the idealization, and it has no sponge-collision term.
- **Request.** The request ρ (statement, witness and any prover coins) is independent of both oracles.
- **The L0 nonce.** Fold 0's attempt nonce is absorbed before anything else in the attempt. So every key that a run makes after choosing L0 nonce n contains n at a fixed position.

### 2.3 Masks

- **L0 to L3.**
  - Each row's mask is a ±1 polynomial of weight 31. The support follows the colex law of the first 2^98 ranks, and the signs are uniform and independent of the rank [cited, `range.md` H1 and H2; `budget/budget.log` section 2]. The inclusion probabilities π_k of the 128 positions are exact rationals with Σ_k π_k = 31 (`budget.PI`).
  - L0 uses the first 2^87 supports [cited, `ledger.md` line 68]. Its constant ρ_0 is cited for that law.
- **L4, L5 and T.**
  - Each accepted mask is uniform on the rounded acceptance set A. With I ⊆ A the inner set of [orbit.md](../../../../akita-l3-column-marginal/research/akita-completeness/admissionlaw/orbit.md), let G_h be the event that the filtered pool succeeds and all k masks of the attempt lie in I.
  - Then Pr[G_h^c] ≤ 1 − g_k with g_k = (1 − 2^-79)(1 − 0.00091)^k, for k = 8, 7 and 5 [cited, `orbit.md` lines 12 to 14].
  - On G_h the masks are independent and uniform on I. Each has mean zero and second-moment matrix (31/128)·Id [cited, `orbit.md` line 16].
- **Markov identity** [proved from the cited laws]. Take a fixed physical input S = (s_1, ..., s_k) and z = Σ_r c_r s_r. Suppose the rows are independent with exactly 31 nonzero entries and fair signs (L0 to L3), or are uniform on I (on G_h). Then E‖z‖² = 31·E(S), where E(S) = Σ_r ‖s_r‖².
  - *Proof.* Cross terms between rows vanish, by independence and mean zero. Within a row, E((c s)_i)² = Σ_j E[c_j²] s²_{i−j}. Summing over i gives Σ_j E[c_j²]·‖s‖² = 31‖s‖². □

### 2.4 Physical energy and the weight model

- **Energy.** The masks multiply the packed physical polynomials. A physical polynomial holds 128 logical digits.
  - 32 coordinates hold one digit each, with weight 1.
  - 96 coordinates hold a sum and a difference of two digits, with weight 2.
  - So E(S) = Σ_logical w·d² with w ∈ {1, 2}. That is 224 per 128 digits, with Σ w² = 416 [inferred from `pack_tensor_base_lift_i8_digits` in field_reduction.rs, read in the archive; `orbit.md` line 11; budget.py W1 and W2].
- **Weight model "free".** The proved table uses only w ≤ 2 for every logical digit. It assumes nothing about which digit sits at which weight.
- **Sensitivity models.** Two premises appear only in the sensitivity tables.
  - "planes" (P1) assumes contiguous digit planes of 128.
  - "same" (P1 and P2) also assumes that all digits of one field element share a position (`budget.field_seg`).

**Witness composition** [cited, [soundness.md](soundness.md) 1.2 and 1.5; `l5.md` section 2; `schedule/referee/D_notes.md` item 2].

| Witness | Response digits | Offset field digits | Binary digits (F and H chains) | Total |
|---|---|---|---|---:|
| S_3 = w^(3) | 393,216: three base-16 digits of y_2 | 337,920: 330·128 cells (300 images from T_2, 30 openings from E_2), 8 base-16 digits | 24,576 | 755,712 |
| S_4 = w^(4) | 131,072: two base-32 digits of y_3 | 96,768: 108·128 cells (96 images, 12 openings), 7 base-32 digits | 24,576 | 252,416 |
| S_5 = w^(5) | 65,536: two base-64 digits of y_4 | 49,152: 64·128 cells (56 images, 8 openings), 6 base-64 digits | 0 | 114,688 |
| S_T = w^(6) | 32,768: two base-64 digits of y_5 | 48,384: 63·128 cells (56 images, 7 openings), 6 base-64 digits | 0 | 81,152 |

- S_3 to S_T have no un-offset non-response digits (soundness.md 1.5).
- The un-offset regions are the root application commitment, about 40% of w^(1), and the L0 and L1 quotient digits in w^(1) and w^(2). They feed only S_1 and S_2. Their bounds (Section 7.1 and Lemma 7.2) use coefficient ranges only and never assume uniform cells.

### 2.5 The edit F'

1. **Base.** Variant Q exactly as in [soundness.md](soundness.md) Section 1, with repairs R1 to R4.
   - Offsets apply at sites T_h (h ≥ 1) and E_h (h ≥ 0).
   - The root application commitment and registered setup commitments get none (R1).
   - The outer chain u_t, u_F1, u_F2 is drawn at T_h, keyed through fold h−1's proof-of-work nonce, before C_{W,h} is computed or absorbed.
2. **Response offsets.** These are new and not in soundness.md.
   - **Draw.** For h = 2, 3, 4 and 5, and for each fold-h attempt, the prover draws u^(h) = Off(K, l). K is the stage key through that attempt's proof-of-work nonce, the key that site T_{h+1} uses. The tag is l = (schedule digest, h, fold, z).
   - **Freshness.** The key contains the attempt nonce, so the offset is fresh per attempt.
   - **Sampling.** Each coordinate is (w mod b) − b/2 from a 32-bit word w. This is exactly uniform because b divides 2^32. The windows are [−136, 119] at h = 2 (b = 256, shifted by −8), [−16, 15] at h = 3, and [−32, 31] at h = 4 and 5.
3. **Tests.**
   - The range test (R1) applies to y_h = z_h + u^(h) in the published interval.
   - The energy cap at L4 and L5 applies to z_h itself. The verifier's norm check runs on the shifted limbs Gŷ − u.
   - The prover decomposes y_h into the published digit planes of w^(h+1).
4. **Verifier.** The verifier recomputes u^(h) and moves the offset terms of the commitment row and the fold row (the A·u terms) to the public side, as Section 1.3 of soundness.md does for the other offsets. The proof carries no offsets, so the cost is +0 bytes.
5. **Caps.** Configuration C\* of Section 1.

### 2.6 Policy P and the probe cap

```
compute everything before fold 0's first attempt once      (history Y_0)
for n in 0 .. 4095:                                        (root phase n)
    run the fold-0 attempt with nonce n; if rejected, continue
    for stage in L1, L2, L3, L4, L5, T:
        try nonces 0 .. 4095 in order and keep the first admitted
        if none is admitted, continue with the next n
    if a post-root tensor factor is zero or a field pool runs out, continue with the next n
    output the proof
abort
any proof-of-work search failure: abort
```

- **Probe cap** [proved].
  - A root phase makes at most 1 + 6·4,096 fold attempts, so the run makes at most 4,096·(1 + 6·4,096) = 100,667,392 = 2^26.585.
  - Proof-of-work searches number at most 100,667,392 + 4,096·498 = 102,707,200, which charges all 498 once-only sites (`ledger.md` P1) once per root phase.
  - Each search hashes at most 2^19 inputs, so the run makes at most 2^45.61 hash evaluations.
- **Selection.** Policy P selects among candidates (soundness.md flag F1). Section 5 never conditions on the selected path. It bounds candidate chains whose private choices are fixed rules.
- **Soundness.** Backtracking across root phases does not affect soundness (soundness.md A6), and the verifier is unchanged.

## 3. Abort and rejection sites

| Site | Event | Action under P | Charged as | Value at C\* |
|---|---|---|---|---|
| X0 | L0 attempt n rejected (range) | next n | ρ_0 in B | 0.003279283 [cited] |
| X1 | L1 attempt rejected | next nonce, then next n | ρ_1 in B | 1.5·10^-9 [cited] |
| X2 | L2 range of y_2 | as X1 | ρ_2 in B | 0.008561429 [proved] |
| X3 | L3 range of y_3 | as X1 | π_3 in B | H_R |
| X4 | L4 masks off G_4, range of y_4, cap | as X1 | 1−g_8, ε_enc, π_4 in B | 0.007256855 [cited], 0.000188211 [cited and proved], H_R |
| X5 | L5 masks off G_5, range of y_5, cap | as X1 | π_5, then 1−g_7 + 31μ_5/ζ in B | H_R; 0.355305679 [proved] |
| XT | T exhausts 4,096 attempts (R3 reduces to energy by Lemma 7.8) | next n | ρ_T' in B | 0.016202960 [proved] |
| R4 | filtered pool runs out (L4, L5, T) | rejects the attempt | inside 1 − g_k | [cited] |
| P1 | once-only proof of work, 498 sites | abort | ε_pow | together with P2, 2^-158.05 [proved, given the cited per-search e^-128] |
| P2 | in-attempt proof of work | abort | ε_pow | as P1 |
| Z | a tensor factor is zero (not found in code; kept as an upper charge) | pre-root: abort. post-root: next n | ε_Z = 94/q^4 pre-root; 94/q^4 inside δ | 2^-121.445 [cited, `ledger.md` row Z] |
| F | field-challenge pool runs out | pre-root: abort. post-root: next n | ε_F = 2^-141; 2^-141 inside δ | H_F |
| L0 loop | all 4,096 root phases fail | abort | (P + π)^4096 | Theorem 4.1 |

Sites that cannot fire on an admitted input (structural admission, overflow guards behind the range test, layout checks) are listed in `ledger.md` lines 70 to 78 [cited].

## 4. Statement

**Candidate chain.** chain_n is the following prover, run on the same oracles and request as P.
- It computes Y_0.
- It runs the fold-0 attempt with nonce n.
- It makes one attempt at nonce 0 at each of L1 to L5.
- At T it keeps the first admitted of nonces 0 to 4,095.
- It stops at its first rejection.

Its private choices (proof-of-work counters, the T nonce) are fixed first-success rules, so it is a candidate in the sense of soundness.md Section 2.

For a stage h of chain_n:
- F_h is the event that chain_n reaches stage h with no proof-of-work failure.
- rej_h is the event that its attempt at h is rejected. At T, rej_T means all 4,096 attempts are rejected.

𝒢 is the σ-algebra of ρ and of the oracle values at inputs that contain no L0 nonce. It determines Y_0.

**Hypothesis quantities.** All three concern the single attempts of chain_n. The suprema are over n and over every 𝒢-history of every admitted request.
- π_3 = sup Pr[F_3 and some coordinate of z_3 + u^(3) leaves [−528, 495] | 𝒢].
- π_4 = sup Pr[F_4 and G_4 and ‖z_4‖² > 791,546,721 | 𝒢].
- π_5 = sup Pr[F_5 and G_5 and some coordinate of z_5 + u^(5) leaves [−2080, 2015] | 𝒢].

**Theorem 4.1.** Assume the model of Section 2 and H_F. Then for every admitted request,

Pr[P aborts] ≤ (P + π_3 + π_4 + π_5)^4096 + ε_pow + ε_Z + ε_F,

where:
- P = ρ_0 + ρ_1 + ρ_2 + (1 − g_8) + ε_enc + ρ_5(ζ) + ρ_T'(ζ) + δ = 0.390794420.
- ε_pow ≤ 2^-158.05, ε_Z = 94/q^4 = 2^-121.445 and ε_F = 2^-141.

Under H_R, (P + π)^4096 ≤ (0.390794420 + 0.58777)^4096 = 2^-128.046, and the total is below 2^-121.42.

*Proof.* Lemma 5.1 and Corollary 5.3 reduce the claim to a per-chain bound B. Section 7 bounds each stage term. Section 8 adds them up. □

## 5. Transfer to the whole run

**Lemma 5.1 (inclusion)** [proved]. Let Pow be the event that some proof-of-work search of P fails, and Pre the event that Z or F occurs before the L0 loop. Let R_n be the event that chain_n hits a rejection, or a post-root Z or F event, before completing, with no proof-of-work failure before it. Then

{P aborts} ⊆ Pow ∪ Pre ∪ ⋂_n R_n.

*Proof.* Fix the oracles and ρ, and suppose P aborts while neither Pow nor Pre occurs. Then P worked through every root phase n = 0, ..., 4095. Fix n.
- P and chain_n run the same fold-0 attempt.
- Whenever chain_n's attempt at a stage is admitted, P's first nonce at the next stage is 0, which is chain_n's next attempt. So P follows chain_n step by step, including the T loop, for as long as chain_n has no rejection.
- If chain_n completed, P would complete root phase n with the same transcript and output a proof, which contradicts the abort.
- chain_n's proof-of-work searches up to its first rejection are searches of P, and none failed.

So R_n holds. □

**Lemma 5.2 (independence)** [proved in the model]. Let D_n be the set of oracle inputs whose absorbed prefix carries L0 nonce n. The sets D_n are pairwise disjoint. R_n is a function of 𝒢 and of the oracles restricted to D_n. Conditional on 𝒢, the events R_0, ..., R_4095 are independent.

*Proof.*
- The nonce occupies a fixed position in every key after it, so different n give different keys. Every query of chain_n after Y_0 extends the prefix that absorbed n, so it lies in D_n.
- Inputs outside ⋃D_n carry no L0 nonce. Their values and ρ generate 𝒢.
- A uniformly random function restricted to disjoint fixed sets gives independent uniform random functions on those sets, independent of its values elsewhere.

Independence holds per candidate chain. The path that P selects is never conditioned on. □

**Corollary 5.3.** Suppose B ≥ Pr[R_n | 𝒢] for every n and every 𝒢-history, with B < 1. Then Pr[P aborts] ≤ Pr[Pow] + Pr[Pre] + B^4096. Also

Pr[R_n | 𝒢] ≤ Σ_{h ∈ {L0, ..., L5, T}} Pr[F_h and rej_h | 𝒢] + δ,

where δ = 94/q^4 + 2^-141 bounds the post-root Z and F events of one chain. The events F_h and rej_h are disjoint across h, because a chain stops at its first rejection. [proved]

## 6. Digit laws and freshness

**Lemma 6.1 (digit laws)** [cited, Lean, `offset/lean/OffsetDigits.lean`, checked in `lean/check.log`: 11 theorems, axioms propext, Classical.choice and Quot.sound only]. Fix an even base b and any integer x, and let u be uniform on [−b/2, b/2). Write x + u = b·t + l with l ∈ [−b/2, b/2).
- (D1, `lowDigit_bijOn`, `twelve_mul_sum_lowDigit_sq`) l is uniform on [−b/2, b/2), and E l² = (b² + 2)/12.
- (D2, `sum_top_sq_le`) E t² ≤ x²/b² + 1/4.
- (D3, `top_add_offset_cases`) t takes only the two values ⌊x/b⌋ and ⌊x/b⌋ + 1.

**Lemma 6.2 (three digits at L2)** [proved]. Let y = z + u with u uniform on [−136, 119], decomposed as y = d_0 + 16 d_1 + 256 t with d_0, d_1 ∈ [−8, 7].
- (d_0, d_1) is uniform on [−8, 7]², so E d_0² = E d_1² = 43/2.
- E t² ≤ z²/65536 + 1/4.

*Proof.*
- l = d_0 + 16 d_1 ranges over [−136, 119], and the map (d_0, d_1) ↦ l is a bijection onto it. l is the representative of y mod 256 in that window, so l = lowDigit_256(y + 8) − 8 and t = top_256(z + (u + 8)).
- Here u + 8 is uniform on [−128, 128). Apply Lemma 6.1 with b = 256 and x = z. □

The range test needs no change. The published interval is [−2184, 1911] = 256·[−8, 7] + [−136, 119], so every admitted y has t ∈ [−8, 7]. The same identity holds at L3, where [−528, 495] = 32·[−16, 15] + [−16, 15], and at L4 and L5, where [−2080, 2015] = 64·[−32, 31] + [−32, 31].

**Lemma 6.3 (freshness)** [proved, standard lazy sampling]. Condition on 𝒢 and let a_1, a_2, ... be the answers to chain_n's oracle queries in the order made. The queries are pairwise distinct (Section 2.2), so the answers are independent, each uniform on its range. Hence any answer a_j is uniform and independent of every function of the other answers.

*Proof.* Query j's input is a function of a_1, ..., a_{j−1}. It is distinct from all earlier inputs, so given a_1, ..., a_{j−1} its value is uniform on its range. The chain rule gives the product law. □

**Consequences used below** [proved from Lemma 6.3 and soundness.md 1.2].
- Each listed object is an answer drawn at its own site.
  - The outer-chain offsets of level h are drawn at T_h, before C_{W,h} is absorbed and before any fold-h mask.
  - The opening offsets of level h are drawn at E_h, before fold h's attempts (`ledger.md` line 102).
  - The fold-h masks of an attempt come after that attempt's nonce and proof of work.
  - The response offset u^(h) comes after the masks.
- Therefore, given S_h and the fold-h masks c_h (and so z_h), the field cells of S_{h+1} and the coordinates of u^(h) are independent and uniform.
- The fold-h mask query depends on C_{W,h}, which depends on the level-h offsets. That does not matter, because the answer to a fresh query is uniform whatever its input.

**Lemma 6.4 (dropping range conditions)** [proved].
- Extend each decomposition beyond its interval, with the top digit unbounded. Then S_{h+1} and E(S_{h+1}) are defined on every outcome of the fold-h attempt.
- Let A'_h be the event that the attempt passes every test that does not read u^(h), that is, the pool and the cap.
- For any X ≥ 0, E[X·1{F_{h+1}}] ≤ E[X·1{F_h}·1{A'_h}].
- On the right side u^(h) is still uniform given (S_h, c_h).

## 7. Stage bounds

All bounds hold for every 𝒢-history and every n. Expectations are over chain_n's fresh answers.

**Good sets.** The good set of each stage is the set of stage inputs on which its bound holds.
- For L0, L1 and L2, the good set is every legal input. The bounds use only coefficient ranges.
- For the energy terms at S_3, S_4, S_5 and S_T, the good set is again every legal input. The bounds are first moments over fresh offsets and masks, so no bad input needs excluding. The cost of a bad input is paid inside the mean.
- For the L3 range, the L4 cap and the L5 range, no good set with a proved bound is known. Those three terms are H_R.

### 7.1 L0 and L1 [cited]

For every root with admitted coefficients and a fresh attempt, one L0 draw overflows with probability at most ρ_0 = 0.0032792826, and one L1 draw with probability at most ρ_1 = 1.5·10^-9 (`carry/argument.md` lines 31 to 37 and 51; `ledger.md` rows X0 and X1, "every input"). The method uses only coefficient conditions on S_0 and S_1, so the un-offset cells of w^(1) are covered. F' does not change L0 or L1.

### 7.2 L2

**Lemma 7.2** [proved, given the cited row bound]. For every legal S_2, the L2 attempt's y_2 leaves [−2184, 1911] with probability at most ρ_2 = 1712285877/(2·10^11) = 0.008561429.

*Proof.*
- Take a coordinate i and write z_i = Σ_{r<30} (c_r s_r)_i.
- **Row bound** [cited]. The rows are independent. carry/argument.md's chord bound gives E e^{θ z_i} ≤ m(θ)^30. Here m(θ) is the larger of the colex-cylinder mixture and the full shell of the products cosh(16θ)^(31−k)·(1 + p(cosh(16θ) − 1))^k with p = min(1, 56/n). It holds for every S_2 whose packed entries satisfy |s| ≤ 16 and ‖s‖² ≤ 14,336 per polynomial, and every legal S_2 does.
- **Offset.** By Lemma 6.3, u_i is independent of z_i and uniform on [−136, 119].
- **Chernoff.** Pr[y_i ≥ 1912] ≤ e^{−1912θ}·E e^{θu}·m(θ)^30 and Pr[y_i ≤ −2185] ≤ e^{−2185θ'}·E e^{−θ'u}·m(θ')^30.
- Take θ = 7/400 and θ' = 39/2000. The upper tails come to 0.008488 and the lower to 0.000074 after a union bound over 131,072 coordinates. The arithmetic is exact with upward exponential enclosures.
- **Check.** With u = 0 and the archive's θ = 0.018, θ' = 0.0206 the script reproduces 0.0047198061 [measured, chain.log]. □

### 7.3 Energy of S_3

**Lemma 7.3** [proved]. For every legal S_2, E[E(S_3) | S_2 and the history] ≤ 26,340,418. This is the extended energy of Lemma 6.4, so no L2 test is conditioned on.

*Proof.* Every weight is at most 2. There are four parts.
1. **Low digits.** The two low digits of y_2 are uniform (Lemma 6.2). They contribute at most 2·262,144·43/2 = 11,272,192.
2. **Top digit.**
   - For each row, E((c s)_i)² = Σ_k π_k s²_{i−k}, with s² ≤ 256 entrywise and ‖s‖² ≤ 56·256. This is at most 256 times the sum of the 56 largest π_k.
   - Over 30 independent fair-sign rows, E z_i² ≤ 105,744.4 for every i.
   - With Lemma 6.2 the top digits contribute at most 2·131,072·(105,744.4/65,536 + 1/4) = 488,513.8.
3. **Field cells.** The 42,240 offset cells are uniform on Z_q (Lemma 6.3). Each of their 8 base-16 digits has E d² ≤ 21.5, computed exactly from the digit law of a uniform element (`budget.field_stats`). They contribute at most 2·337,920·21.5 = 14,530,560.
4. **Binary digits.** The 24,576 binary digits lie in {−1, 0} and contribute at most 49,152.

The total is 26,340,417.7. □

### 7.4 L3

Pr[F_3 and rej_3] ≤ π_3 by definition. L3 has 12 unfiltered rows, no cap and only the range test (`ledger.md` R1; `schedule/referee/D_notes.md` item 2).

### 7.5 Energy of S_4

**Lemma 7.5** [proved]. E[1{F_4}·E(S_4)] ≤ μ_4 = 29,430,734.

*Proof.* By Lemma 6.4 it is enough to bound E[1{F_3}·E(S_4)] with the extended energy. There are four parts.
1. **Low digits.** The low digits of y_3 are uniform (Lemma 6.1 with b = 32). They contribute at most 2·65,536·85.5 = 11,206,656.
2. **Top digits.**
   - By D2, E[t_i² | z_3] ≤ z_{3,i}²/1024 + 1/4.
   - By the fair-sign moments, E[Σ_i w_i z²_{3,i} | S_3] = Σ_{r,j} s²_{r,j}·Σ_k π_k w_{j+k} ≤ 62·E(S_3), since w ≤ 2 and Σ π_k = 31.
   - With Lemma 7.3 and E[1{F_3} E(S_3)] ≤ 26,340,418, they contribute at most 62·26,340,418/1024 + 2·65,536/4 = 1,627,598.
3. **Field cells.** The 108·128 cells are uniform, with 7 base-32 digits and E d² ≤ 85.5 each. They contribute at most 1,838,592 + 14,708,736.3.
4. **Binary digits.** At most 49,152. □

### 7.6 L4

**Lemma 7.6** [cited and proved]. Pr[F_4 and rej_4] ≤ (1 − g_8) + ε(μ_4) + π_4 = 0.007256855 + 0.000188211 + π_4.

*Proof.*
- **Split.** rej_4 ⊆ G_4^c ∪ (G_4 and a range failure) ∪ (G_4 and a cap failure). The last part is at most π_4.
- **Encoding charge** [cited]. On G_4 the orbit.md encoding charge gives Pr[range failure | S_4] ≤ ε(E(S_4)), with ε(E) = min(256H, 256c + (H − c)E/b), b = 361,267 and 256H = 0.000591. Its port to the tested value y_4 = z_4 + u^(4) averages the two thresholds over the 64 offsets (`budget.encoding_bound(True)`, `orbit.md` lines 32 to 57). With no offset the port reproduces the archive's 148,352 ppb [measured, `budget/budget.log` line 36].
- **Jensen** [proved]. ε is concave, nondecreasing and nonnegative at 0. So 1{F_4}·ε(E) ≤ ε(1{F_4}·E), and Jensen gives E[1{F_4}·ε(E(S_4))] ≤ ε(μ_4). □

### 7.7 Energy of S_5

**Lemma 7.7** [proved]. E[1{F_5}·E(S_5)] ≤ μ_5 = 56,354,242.

*Proof.* There are three parts.
1. **Low digits.** The low digits of y_4 contribute at most 2·32,768·341.5 = 22,380,544 (Lemma 6.1 with b = 64).
2. **Top digits.**
   - By Lemma 6.4 and D2, they contribute at most 2·E[1{F_4}·1{A'_4}·‖z_4‖²]/4096 + 2·32,768/4.
   - On G_4, the identity of Section 2.3 gives E‖z_4‖² = 31·E(S_4). Off G_4 the cap bounds ‖z_4‖². So E[1{F_4}·1{A'_4}·‖z_4‖²] ≤ min(cap_L4, 31μ_4 + (1 − g_8)·cap_L4) = cap_L4.
   - The part is at most 402,881.4.
3. **Field cells.** The 64·128 uniform cells with 6 base-64 digits contribute at most 4,196,352.1 + 29,374,464.7. □

### 7.8 Terminal acceptance

**Lemma 7.8 (Lemma T at the new cap)** [proved, rerunning `l5.md` Lemma T]. For every legal S_T and cap_T ≤ 49,152², a terminal attempt on G_T is accepted if and only if ‖z_T‖² ≤ cap_T.

*Proof.*
- A packed base-64 entry has magnitude at most 64, so |z_j| ≤ 5·31·64 = 9,920 < 2^15.
- A coefficient v costs 9 + ⌊u/256⌋ bits with u ≤ 2|v| [cited, `l5.md`].
- By Cauchy-Schwarz, Σ|z_j| ≤ √(16,384·cap_T) < 128·38,419.
- At cap_T = 1,475,955,481 the payload is therefore at most 147,456 + 38,419 = 185,875 bits, within 196,608.
- The script asserts this for every configuration with S_eff = min(cap_T, 49,152²). □

### 7.9 Terminal mean, variance and units

**Lemma 7.9** [proved]. Fix a history through the L5 masks with S_5 legal and ‖z_5‖² ≤ ζ. Over u^(5) and the level-5 field offsets (Lemma 6.3), E(S_T) is a sum of independent units. There are 16,384 response units X_i = w_{l,i} l_i² + w_{t,i} t_i², one per coordinate of y_5, and 8,064 field units, one per Z_q cell with its 6 digits. Then:

1. E[E(S_T)] ≤ m\*(ζ) = 44,244,736.8 + 2ζ/4096.
2. Σ Var(X) ≤ V(ζ) = [256·(√v_2 + 1/2) + 2√ζ/64]² + 8,064·4·(Σ_{k<6} sd(d_k²))². Here v_2 = Var(l²) for l uniform on [−32, 31], and d_k is the k-th digit of a uniform element of Z_q.
3. X − E X ≤ M(ζ) = max(10,248, 2·1024 + 2(2√ζ/64 + 1)) for every unit.

*Proof.*
1. **Mean.** The low digits are uniform (D1). D2 gives Σ w_t E t² ≤ 2‖z_5‖²/4096 + 2·16,384/4. The field cells are uniform. The fixed part totals 44,244,736.8.
2. **Variance.**
   - Var(l²) = v_2 exactly.
   - By D3, t ∈ {T, T+1} with T = ⌊z_i/64⌋. So Var(t²) ≤ (2T + 1)²/4 and sd(t²) ≤ |z_i|/64 + 1/2, since |2T + 1| ≤ 2|z_i|/64 + 1.
   - Minkowski's inequality in ℓ² over i, with Σ w² ≤ 4·16,384 = 256² and Σ w_t² z_i² ≤ 4‖z_5‖², bounds the response part.
   - For a field unit, sd ≤ Σ_k w_k sd(d_k²) ≤ 2 Σ_k sd(d_k²).
   - The units are independent, so the variances add.
3. **Unit bound.**
   - A response unit has l² ≤ 1024 and t² − E t² ≤ |2T + 1| ≤ 2√ζ/64 + 1.
   - A field unit is at most 2·Σ_k max d_k² = 10,248, from the exact digit laws. □

At ζ = 5,006,351,261 the script gives m\* = 46,689,244.2, V = 81,988,203,604 (standard deviation 286,336) and M = 10,248 [proved, chain.log].

### 7.10 Terminal with retries

**Lemma 7.10** [proved]. Under the conditioning of Lemma 7.9, and for every integer x with m\* < x ≤ ⌊cap_T/31⌋, let Ex be the event that each of the 4,096 T attempts on the extended S_T has G_T^c or ‖z_T‖² > cap_T. Ex is defined whether or not S_T is legal. Then

Pr[Ex] ≤ tail(x − m\*) + exp(−4096·g_5·(1 − 31x/cap_T)),

with tail(t) = min(V/(V + t²), exp(−t²/(2(V + Mt/3)))).

*Proof.*
- **Tail of the energy.** Pr[E(S_T) ≥ x] ≤ Pr[E(S_T) − E E(S_T) ≥ x − m\*]. Cantelli bounds this by V/(V + t²). Bernstein's inequality for independent centered units bounded above by M, with variance sum at most V, bounds it by exp(−t²/(2(V + Mt/3))) [cited, Boucheron, Lugosi and Massart, *Concentration Inequalities*, 2013, Corollary 2.11].
- **One attempt.** Given S_T with E(S_T) < x, one attempt has G_T and ‖z_T‖² ≤ cap_T with probability at least Pr[G_T]·Pr_I[‖z_T‖² ≤ cap_T] ≥ g_5·(1 − 31x/cap_T), by Markov with the identity of Section 2.3. No legality of S_T is needed.
- **Retries.** Each attempt absorbs its nonce before its masks, so the attempts are independent given S_T (Lemma 6.3).
- Proof-of-work failures are charged to ε_pow.
- The count-at-the-mean branch 1/512 (`orbit.md`) is not used.
- Nothing follows T, so keeping the first admitted T nonce biases no later bound. □

At C\*, x = 47,536,766 (2.96 standard deviations above m\*). The Bernstein tail is 0.01454, the retry factor is 0.001666, and ρ_T' = 0.016202960 [proved, chain.log].

### 7.11 L5 and T together

**Lemma 7.11** [proved]. For every ζ ∈ (0, cap_L5],

Pr[F_5 and rej_5] + Pr[F_T and rej_T] ≤ π_5 + (1 − g_7) + 31μ_5/ζ + ρ_T'(ζ),

where ρ_T'(ζ) is the bound of Lemma 7.10 at ζ.

*Proof.*
- The two events on the left are disjoint, so their probabilities add to the probability of their union. That union lies in the union of four events.
  1. F_5 and G_5^c, with probability at most 1 − g_7.
  2. F_5, G_5 and a range failure, with probability at most π_5.
  3. F_5, G_5 and ‖z_5‖² > ζ. By Markov with the identity and Lemma 7.7 its probability is at most 31μ_5/ζ. This event contains the cap rejection because ζ ≤ cap_L5.
  4. F_5, ‖z_5‖² ≤ ζ and Ex. Condition on the history through the L5 masks, which fixes z_5, and apply Lemma 7.10. The L5 range test is not conditioned on (Lemma 6.4).
- On F_T the L5 range test passed, so S_T is legal. By Lemma 7.8 a rejected attempt on G_T then has ‖z_T‖² > cap_T, so rej_T ⊆ Ex. With ‖z_5‖² ≤ ζ this is event 4. With ‖z_5‖² ∈ (ζ, cap_L5] it is event 1 or event 3. □

At C\*, ζ = 5,006,351,261, which is 0.8588·cap_L5. Then 1 − g_7 + 31μ_5/ζ = 0.355305679.

The analysis threshold ζ can sit below the protocol cap. A larger protocol cap never hurts completeness. It enters only through ζ ≤ cap_L5.

### 7.12 Small terms

- **ε_pow.** One search with a g-bit target over 2^{g+7} counters fails with probability (1 − 2^-g)^{2^{g+7}} ≤ e^-128 [cited, `ledger.md` line 159]. Over 102,707,200 searches, ε_pow ≤ 2^-158.05 [proved].
- **ε_Z.** ε_Z = 94/q^4 = 2^-121.445 before the loop [cited, `ledger.md` row Z, from (22 + 20 + 18 + 17 + 17)/q^4]. The same figure is charged once more per chain inside δ, as an over-count.
- **ε_F.** ε_F = 2^20·2^-161 = 2^-141 under H_F, both before the loop and per chain.
- **δ.** δ = 94/q^4 + 2^-141 = 2.762·10^-37.

## 8. Assembly

By Corollary 5.3 and Lemmas 7.2 to 7.11, every chain satisfies

Pr[R_n | 𝒢] ≤ ρ_0 + ρ_1 + ρ_2 + π_3 + (1 − g_8) + ε_enc + π_4 + π_5 + (1 − g_7 + 31μ_5/ζ) + ρ_T'(ζ) + δ = P + π_3 + π_4 + π_5.

| Term | Value at C\*, rounded up | Status |
|---|---:|---|
| ρ_0 | 0.003279283 | cited |
| ρ_1 | 0.0000000015 | cited |
| ρ_2 | 0.008561429 | proved (cited row bound) |
| 1 − g_8 | 0.007256855 | cited |
| ε_enc | 0.000188211 | cited charge, proved Jensen |
| 1 − g_7 + 31μ_5/ζ | 0.355305679 | proved (cited g_7) |
| ρ_T' | 0.016202960 | proved (cited g_5 and Bernstein) |
| δ | 2.8·10^-37 | cited and H_F |
| **P** | **0.390794420** | |

- Under H_R, B ≤ 0.390794420 + 0.58777 = 0.97856, and B^4096 = 2^-128.046.
- Adding ε_pow, ε_Z and ε_F gives ε < 2^-121.42 (2^-121.4298 before rounding) [proved, chain.log, float sum of four powers of two].

## 9. Numeric appendix

`completeness/chain.py` produced every number here (`python3 -I chain.py > chain.log`, about 14 s). It uses exact rationals, upward enclosures of exp, cosh and √, and upward rounding on a 10^-12 grid.
- Floats are used only to choose θ, ζ and x. The bound at the chosen point is exact.
- The final allowance check and the ε sum are floats with a margin of at least 0.01 bits.
- Caps and bytes come from the planner at revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719 (`pricing/planner-revision.txt`, probe patch `pricing/planner-probe.patch`). Each run is `env W2_CAPMUL_4=… W2_CAPMUL_5=… W2_CAPMUL_T=… w2_probe plan canonical`, and the outputs are in `completeness/planner/*.tsv`.

**Proved table (weight model "free", no layout premise).** All rows except "published" use L4 ×1.02. "Allowance" is the largest π_3 + π_4 + π_5 with (P + π)^4096 ≤ 2^-128. A negative allowance means the configuration does not close.

| Configuration | Bytes | Δ | SIS bits L5 / T | P | Allowance |
|---|---:|---:|---|---:|---:|
| published | 73,231 | 0 | 195.835 / 195.835 | 2.22427 | −1.24570 |
| L5×2 | 73,231 | 0 | 184.175 / 195.835 | 1.62504 | −0.64646 |
| L5×2.23 | 73,231 | 0 | 184.175 / 195.835 | 1.56321 | −0.58464 |
| L5×3 | 73,231 | 0 | 173.575 / 195.835 | 1.42524 | −0.44666 |
| L5×4 | 73,231 | 0 | 173.575 / 195.835 | 1.32534 | −0.34676 |
| L5×2, T×1.1 | 73,437 | 206 | 184.175 / 195.835 | 1.62504 | −0.64646 |
| L5×2, T×1.2 | 73,633 | 402 | 184.175 / 195.835 | 1.62504 | −0.64646 |
| L5×2, T×1.3 | 73,822 | 591 | 184.175 / 195.835 | 0.62504 | 0.35354 |
| L5×2, T×1.4 | 74,003 | 772 | 184.175 / 195.835 | 0.62504 | 0.35354 |
| L5×2, T×1.5 | 74,178 | 947 | 184.175 / 184.175 | 0.62504 | 0.35354 |
| L5×2, T×2 | 74,976 | 1,745 | 184.175 / 184.175 | 0.62504 | 0.35354 |
| L5×4, T×1.1 | 73,437 | 206 | 173.575 / 195.835 | 1.32534 | −0.34676 |
| **L5×4, T×1.3 (C\*)** | **73,822** | **591** | **173.575 / 195.835** | **0.39079** | **0.58778** |
| L5×4, T×1.4 | 74,003 | 772 | 173.575 / 195.835 | 0.32534 | 0.65324 |
| L5×4, T×1.5 | 74,178 | 947 | 173.575 / 184.175 | 0.32534 | 0.65324 |
| L5×4, T×2 | 74,976 | 1,745 | 173.575 / 184.175 | 0.32534 | 0.65324 |

- Without a T raise, the terminal mean m\* is at or above ⌊cap_T/31⌋, so the terminal has no bound and counts as 1. That is why every row without a T raise of at least 1.3 fails.
- The cheapest closing configuration in this model is T ×1.3 at +591 bytes. C\* takes L5 ×4 because it has the larger allowance at the same price.
- T ×4 (75,163 bytes, `planner/L4x1.02_L5x4_Tx4.tsv`) exceeds 49,152², so Lemma 7.8 would need the truncated threshold. It is not used.
- Every planner run keeps `z_payload_bytes` at 24,576 and the schedule minimum at 169.070 bits [measured].

**Chosen configuration, components** [proved, chain.log].
- **E(S_4) ≤ 29,430,734.**
  - Low digits 11,206,656.
  - Top digits 1,627,598.
  - 12 openings 1,838,592.
  - 96 images 14,708,736.3.
  - Binary 49,152.
- **E(S_5) ≤ 56,354,242.**
  - Low digits 22,380,544.
  - Top digits 402,881.4.
  - 8 openings 4,196,352.1.
  - 56 images 29,374,464.7.
- **Terminal.**
  - The fixed part is 44,244,736.8, with ζ = 5,006,351,261 and m\* = 46,689,244.2.
  - V = 81,988,203,604, M = 10,248 and x = 47,536,766, against ⌊cap_T/31⌋ = 47,611,467. So 1 − 31x/cap_T = 0.001569.

**Sensitivity to layout premises** [proved under the premise named].

| Premise | Cheapest closing configuration | Bytes | P | Allowance |
|---|---|---:|---:|---:|
| P1 ("planes") | L5×2, T×1.2 | 73,633 (+402) | 0.55060 | 0.42797 |
| P1 ("planes") | L5×4, T×1.3 | 73,822 (+591) | 0.28811 | 0.69047 |
| P1 and P2 ("same") | L5×2 | 73,231 (+0) | 0.49845 | 0.48012 |
| P1 and P2 ("same") | L5×4 | 73,231 (+0) | 0.33780 | 0.64077 |
| P1 and P2 ("same") | published | 73,231 (+0) | 0.97131 | 0.00727 |

Under P1 and P2 the change closes at 0 bytes. Code reading supports both premises [inferred, `finalize.rs` `balanced_decompose_centered_i32_i8_into` writes planes of [i8; D], and `witness_emission.rs` `emit_witness_e_planes` writes typed planes contiguously]. They are not proved here, so the proved result does not use them.

**Final ε against the hypothesis budget** [proved; the π values are illustrations, not claims].

| Configuration | π = 0.05 | π = 0.10 | π = 0.20 |
|---|---:|---:|---:|
| C\* | 2^-4,841 | 2^-4,206 | 2^-3,110 |
| L5×4, T×1.4 | 2^-5,791 | 2^-5,052 | 2^-3,804 |
| L5×2, T×1.3 | 2^-2,322 | 2^-1,900 | 2^-1,137 |

At any of these π the total ε is the tensor charge 2^-121.445 plus at most 2^-158.

## 10. Referee section

**Proved bounds against measurements.** The measurements are from the real un-offset prover at published caps, on 59 admitted transcripts (`runs/results.md`) [measured]. A proved upper bound below a measured rate would be a bug. None was found.

| Quantity | Proved (C\*, free) | Measured | Comparable? |
|---|---:|---:|---|
| mean E(S_3) | 26,340,418 | 22,703,581 (dense control) | yes, bound above |
| mean E(S_4) | 29,430,734 | 23,426,756 (per-transcript max 23,569,594) | yes, bound above |
| mean E(S_5) | 56,354,242 | 44,393,409 (max 44,721,905) | yes, bound above |
| mean E(S_T) | 45,115,836 (mean bound at cap_L5) | 34,513,011 (max 34,743,832) | yes, bound above |
| L4 range, one attempt | 0.000188 | 0 in 241,664 | yes |
| L4 off G_4 | 0.007257 (not a rejection rate) | 0 rejections | not a rate of the same event |
| L5 cap, one attempt | 0.355 | 0 in 241,664 | yes |
| T exhaustion | 0.0162 | 0 rejected attempts | yes |
| L3 and L5 range | H_R | at most 0.0793; 22 in 241,664 | hypothesis |
| L0 to L2, one attempt | 0.00328, 1.5·10^-9, 0.00856 | at most 2 nonces used | no rate measured |

**A near miss, explained.** The per-transcript maximum of S_4's mean energy (23,569,594) exceeds the "same" bound (23,553,290) by 16,304. This is not a counterexample, for two reasons (inferred).
1. The field cells of S_4 are fixed before the L3 attempts. So a per-transcript mean conditions on one draw of them, whose energy has a standard deviation of about 143,000 across transcripts. The bound averages over that draw, and the all-transcript mean of 23,426,756 is below it.
2. The run is the un-offset protocol, whose digit laws differ.

The proved table uses the "free" bound, 29,430,734.

**Pitfalls checked.**
1. Dropping an indicator needs X ≥ 0. Every dropped indicator multiplies an energy, a norm or an encoding charge with ε(0) ≥ 0.
2. Conditioning on a range test that reads u^(h) would bias u^(h). Every energy bound drops that test first (Lemma 6.4). The terminal bound drops the L5 range test and keeps only ‖z_5‖² ≤ ζ.
3. Only T uses retries inside a chain, and nothing follows T. Earlier stages use single attempts, so no bound conditions on a selected attempt.
4. Independence across chains comes from disjoint key sets. It would fail if any key after the L0 attempt omitted the nonce, for example an H_off key K that is a digest of challenges only. soundness.md 1.1 makes K the message encoding, which includes the nonce.
5. The un-offset regions of w^(1) and w^(2) enter only through Section 7.1 and Lemma 7.2, which use coefficient ranges.
6. The outer-chain offsets at T_h precede the fold-h masks that consume C_{W,h}. Lemma 6.3 needs freshness of the mask answer, not independence of its input.
7. The count at the mean (1/512) and its unchecked 5-row and 7-row versions are not used.
8. Lemma T was rechecked at each new cap. It fails above 49,152², which is why T ×4 is excluded.
9. The proof-of-work count charges the once-only sites per root phase, which over-counts.
10. The Markov identity on G_h uses the exact second moment (31/128)·Id of the uniform law on I. The bound on E[‖z_4‖²·1{pass}] charges cap_L4 off G_4, because masks in A \ I are still accepted.

**Errors found and fixed during this work.**
1. Lemma T fails for cap_T above 49,152². Lemma 7.8 now asserts the payload bound per configuration.
2. The L2 top digit had been bounded with x = z − 8. Lemma 6.2 gives x = z exactly.
3. Earlier figures used the "same" layout. The proved table now uses "free".
4. The terminal had a one-attempt Markov bound of 0.95. It is replaced by retries plus a Cantelli or Bernstein tail.
5. The terminal center now uses ζ instead of cap_L5, and the tail takes the smaller of Cantelli and Bernstein. Together these move the cheapest closing T multiplier from 1.5 to 1.3 and saves 356 bytes.
6. The 1/512 branch was dropped, so the result does not rest on an unchecked count.

**What would falsify each step.**
- **Lemma 6.1.** A failing Lean check.
- **Lemmas 7.3, 7.5 and 7.7.**
  - An implementation of F' whose mean successor energy, averaged over fresh offsets and masks, exceeds the bound on some legal input.
  - A logical digit with weight above 2.
- **Lemma 7.9.** A variance of E(S_T) given z_5 above V on F'.
- **Lemma 7.8.** A terminal rejection for payload or for the 16-bit fit with ‖z_T‖² ≤ cap_T.
- **Lemma 5.2.** A cached challenge or offset reused across root phases.
- **Cited constants.** An input whose one-draw rate exceeds ρ_0 or ρ_1, a pool failure rate above 2^-79, or I having relative mass below 1 − 0.00091.

## 11. Not proved

1. **H_R.** The bound π_3 + π_4 + π_5 ≤ 0.58777. Rigor would need a range tail for every legal S_3 and S_5 and a cap tail at L4. The archive has none (`ledger.md` open-work rows 1 and 5, lines 194 and 198). Bentkus-Dzindzalieta gives F3 ≤ 0.655 only on sampled inputs (`range.md` item 4).
2. **H_F.** The decoder is not archived (`ledger.md` line 25).
3. **Soundness of F'.**
   - The response-offset rows (the A·u terms in the commitment and fold rows) and the shifted norm check are not in soundness.md.
   - β grows by b/2 per coordinate.
   - The cap changes are supported only by the planner's SIS bits.
4. **Acceptance.** That the verifier accepts every completed run of F' is argued from the row equations, not proved.
5. **Model.**
   - The random oracle with full-prefix keys and no sponge-collision term.
   - H_off independent of H_FS (R2).
   - A request chosen without oracle access (soundness.md flag F3).
6. **Tensor factor.** Whether the zero tensor-factor event exists in code. It is charged anyway.
7. **Cited, not re-verified here.**
   - ρ_0, ρ_1 and the L2 row bound (carry/argument.md).
   - g_k and the law on I (orbit.md, proof.md, annulus.md).
   - The encoding charge and its offset port (budget.py).
   - The colex inclusion probabilities (budget.py).
   - The packing weights (code reading).
   - The witness compositions (soundness.md 1.5, l5.md, schedule/referee/D_notes.md).
   - The Rice cost formula (l5.md).
   - The proof-of-work search range and its e^-128 (ledger.md).
8. **Layout premises.** P1 and P2 are not proved and not needed for C\*.
9. **Cost.** No implementation of F' or P exists, and nothing was measured on F'.
   - The prover's worst case is 100,667,392 fold attempts.
   - Its expected number of root phases is at most 1/(1 − B) (inferred).
   - The verifier cost of the response-offset terms is not estimated.
10. **Bytes.** 73,822 is the planner's estimate, not a built proof.

## 12. Files

| Path | Content |
|---|---|
| `offset/completeness.md` | this note |
| `offset/completeness/chain.py` | every constant of Sections 7 to 9 (imports `offset/budget/budget.py`, read only) |
| `offset/completeness/chain.log` | its output |
| `offset/completeness/planner/*.tsv` | 17 planner runs: caps, bytes, SIS bits |
