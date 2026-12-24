# Completeness of the offset prover at the fp32 direct schedule, version 2

**Verdict: PROVED.** No probabilistic hypothesis remains. H_R of [completeness.md](completeness.md) is gone, and with it the π_4 term of [hr.md](hr.md). The proof rests on the following non-probabilistic premises.

- **L.** The code layout premise of hr.md Section 2 (fold rows, packing map, digit planes, S_3 and S_5 cell kinds), inferred from Akita revision 999b59f0.
- **H_F.** The field-challenge decoder fails with probability at most 2^-161 per message, on at most 2^20 messages before the L0 loop and 2^20 per candidate chain (completeness.md Section 1).
- **Model.** Random oracles with full-prefix keys and no sponge-collision term. H_off is independent of H_FS (repair R2). The request is chosen without oracle access (soundness.md flag F3).
- **Cited constants.** These are used as stated in their sources and not re-derived (Section 12, item 4).

**Numbers.**
- **Root phases.** N = 256: L0 nonces 0 to 255.
- **Retries.** Policy P tries up to 4,096 nonces at each of L1 to T and keeps the first admitted. The candidate chain makes one attempt at each of L1 to L3 and keeps the first admitted of 4,096 at L4, L5 and T.
- **Hash budget.** P adds no retry beyond completeness.md's P, so the budget is soundness-fprime.md's H(256). That is 6,291,712 fold attempts, 6,419,200 proof-of-work searches and at most 2^41.614 hash evaluations (2^42.022 under the code-only E_plan bound).
- **Configuration C1.** L4 cap 776,026,197 (published), L5 cap 1,603,011,704 (published ×1.1, same key 2^44) and T cap 1,135,350,370 (published). The planner estimates **73,231 bytes**, the published count [measured, `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv`].
- **Bound.** Per chain B ≤ 0.451488, and B^256 ≤ 2^-293.69. The abort bound is

  Pr[P aborts] ≤ B^256 + ε_pow + ε_Z + ε_F = 2^-293.69 + 2^-162.05 + 2^-121.445 + 2^-141 **< 2^-121.4454**.

Research note, 24 December 2026. It replaces completeness.md Theorem 4.1, whose verdict was PROVED UNDER NAMED HYPOTHESES, and closes the inequality that hr.md left open. Nothing here changes an implementation. Labels follow completeness.md.
- **proved** means proved here, with exact rational arithmetic and upward enclosures in `completeness-v2/v2.py`.
- **cited** means a named result in another file, used as stated there.
- **sampled** and **measured** results are never proof steps.

## 1. What changed, and why it closes

**The open step in version 1.** hr.md bounded π_4, the L4 cap failure of a single attempt, by Markov on ‖z_4‖². That gives 0.922 at C\*, and no lever closed it (hr.md Section 7). The premise shared by every failed fix was that L4 gets one attempt, so its cap failure must be small for every S_4. That premise is false for the real prover, which retries.

**The restructuring.**
1. **L4 retries.** The candidate chain keeps the first admitted of 4,096 L4 attempts, as P does. The L4 term splits into two parts.
   - Entry: Pr[E(S_4) > E\*_4].
   - Exhaustion: all 4,096 attempts fail on a good S_4.
   - One attempt on a good S_4 is admitted with probability at least about 0.0186. Exhaustion then costs e^-76.
2. **Entry is a concentration bound.** E(S_4) is the energy of the L3 fold's digits. Its mean sits 1.49M below cap_L4/31. Lemma 5.4 proves that it rarely moves that far. This is the new mathematics. It splits ‖z_3‖²_w into an exact mean, a variance-bounded fluctuation and a small mean-bounded remainder.
3. **Selection bias at L5.** The first admitted L4 attempt is selected. The selected attempt's offsets u^(4) are biased by the L4 range test. Lemma 5.3 bounds any nonnegative function of the selected attempt by its single-attempt value under the cap-only event A'_4, times r̄_4 ≤ 1.398. Under A'_4, u^(4) is fresh. The field cells of S_5 are drawn before the L4 attempts, so selection never touches them.
4. **L5 and T retry the same way.** The L5 range term becomes a Markov bound over the state S_5, with threshold θ_5, plus an exhaustion term.
5. **Caps.** At the published L5 cap the bound is only B ≤ 0.9009, so B^256 ≤ 2^-38.6 (Section 9). L5 ×1.1 keeps the planner's 73,231 bytes and the key 2^44, and closes with room. L4 and T stay at their published caps.

**Not applied at L3.** Retrying L3 would replace π_3 by a Markov bound over S_3 on the L3 range probability. With only the annealed bound E π_3(S_3) ≤ 0.119194, Markov gives at least 0.119194/θ ≥ π_3 for every θ ≤ 1. So it cannot gain, and L3 keeps one attempt.

## 2. Model, edit and caps

Everything in completeness.md Section 2 carries over unchanged, except the following three items.
- The loop bound is N = 256 (Section 3).
- The caps are C1.
- The weight model is premise L instead of "free" (below).

The parts that carry over unchanged:
- **2.1** schedule and tests.
- **2.2** oracles, full-prefix keys, the L0 nonce.
- **2.3** masks.
  - L0 to L3: the colex law with fair independent signs and inclusion probabilities π_k, Σ π_k = 31.
  - L4, L5 and T: uniform on I on G_h, with Pr[G_h^c] ≤ 1 − g_k and second moment (31/128)·Id.
  - The Markov identity E‖z‖² = 31·E(S).
- **2.4** physical energy E(S) = Σ_logical w·d², with w ∈ {1, 2}.
- **2.5** the edit F': variant Q with repairs R1 to R4, and response offsets u^(h) at h = 2 to 5, drawn per attempt from H_off, uniform on [−b/2, b/2) (shifted by −8 at h = 2), costing 0 bytes.

**Weight model.** All bounds below assume premise L (hr.md Section 2). L fixes three things.
- **Logical weights.** w_j = 1 if j ≡ 0 (mod 4), else 2 (`budget.logical_weights`).
- **Physical weights.** The packed coordinate x holds one digit with ω_x = 1 for x ∈ [0,16) ∪ [64,80). Otherwise it holds a + b or b − a of two digits, with ω_x = 2 (`budget.packed_weights`, mirror `range/gen_inputs.py` `pack`).
- **Alignment and planes.** Response digits are aligned by coordinate. All digits of one Z_q coefficient share its logical index (completeness.md P1 and P2).

Under the "free" model (w ≤ 2 only), the fixed part of E(S_4) alone exceeds cap_L4/31, so the L4 entry cannot close without L (Section 11, R8).

**Caps** [measured, planner at revision 999b59f0, `completeness-v2/planner/run.sh`]:

| Run | L4 cap (key) | L5 cap (key) | T cap (key) | Bytes | SIS bits fold 3 / fold 4 / T |
|---|---|---|---|---:|---|
| published | 776,026,197 (2^43) | 1,457,283,367 (2^44) | 1,135,350,370 (2^44) | 73,231 | 173.840 / 195.835 / 195.835 |
| **C1** | 776,026,197 (2^43) | **1,603,011,704** (2^44) | 1,135,350,370 (2^44) | **73,231** | 173.840 / 195.835 / 195.835 |
| L4×1.02, L5×1.1 | 791,546,721 (2^43) | 1,603,011,704 (2^44) | 1,135,350,370 (2^44) | 73,231 | 173.840 / 195.835 / 195.835 |
| L5×1.116 | 776,026,197 (2^43) | 1,626,328,238 (2^44) | 1,135,350,370 (2^44) | 73,231 | 173.840 / 195.835 / 195.835 |

- The schedule minimum is 169.070 bits (folds 0 to 2) in every run.
- C1 differs from the published plan only in the L5 cap line (`diff` of the two TSVs).

## 3. Policy P_256 and the hash budget

```
compute everything before fold 0's first attempt once      (history Y_0)
for n in 0 .. 255:                                         (root phase n)
    run the fold-0 attempt with nonce n; if rejected, continue
    for stage in L1, L2, L3, L4, L5, T:
        try nonces 0 .. 4095 in order and keep the first admitted
        if none is admitted, continue with the next n
    if a post-root tensor factor is zero or a field pool runs out, continue with the next n
    output the proof
abort
any proof-of-work search failure: abort
```

This is completeness.md's P with 4,096 replaced by 256 in the outer loop.

**Counts** [proved, v2.log; cited, soundness-fprime.md Section 4 and `soundness-fprime/qmax.log` row N = 256].
- Fold attempts: 256·(1 + 6·4,096) = 6,291,712.
- Proof-of-work searches: 6,291,712 + 256·498 = 6,419,200.
- Hash evaluations: at most 2^41.614 (2^42.022 if only E_plan < 2^32 is used). That is 7.78 bits over the sequential first-admitted prover.

**Admissibility (W1).** Definition 9.2 S2 of the paper needs the worst-case honest H_FS count to be at most Q_max. No Q_max is published (soundness-fprime.md Section 4). So the schedule must record Q_max ≥ 2^41.62 (2^42.03 under the code-only bound) and bind N = 256 into the digest (R10). This is a soundness-side premise of the schedule, not a step of this proof.

## 4. Candidate chain, transfer and independence

**Definition (chain_n, version 2).** chain_n is the following prover on the same oracles and request as P_256.
- It computes Y_0 and runs the fold-0 attempt with nonce n.
- It makes one attempt, at nonce 0, at each of L1, L2 and L3.
- At each of L4, L5 and T it tries nonces 0 to 4,095 in order and keeps the first admitted.
- It stops at its first rejection, its first exhausted stage, or a post-root Z or F event.

Its private choices (proof-of-work counters, the kept nonces at L4, L5 and T) are fixed first-success rules. So it is a candidate in the sense of soundness.md Section 2.

**Lemma 4.1 (inclusion)** [proved; completeness.md Lemma 5.1 with two changes]. Let Pow be the event that a proof-of-work search of P_256 fails. Let Pre be a Z or F event before the loop. Let R_n be the event that chain_n fails as above, with no proof-of-work failure before it. Then

{P_256 aborts} ⊆ Pow ∪ Pre ∪ ⋂_{n<256} R_n.

*Proof.* Fix the oracles and the request. Suppose P_256 aborts while neither Pow nor Pre occurs. Then P_256 runs every root phase n < 256. Fix n.
- P_256 and chain_n run the same fold-0 attempt.
- **L1 to L3.** chain_n's attempt is nonce 0, which is P_256's first nonce.
- **L4, L5 and T.** Both try nonces 0, 1, ... in the same order with the same admission rule, so they keep the same nonce.
- So P_256 follows chain_n step by step for as long as chain_n has not failed.
- If chain_n completed, P_256 would output its proof. That contradicts the abort, so R_n holds.
- chain_n's searches are searches of P_256, and none failed. □

**Lemma 4.2 (independence)** [proved in the model; completeness.md Lemma 5.2, with W6]. Let D_n be the oracle inputs whose absorbed prefix carries L0 nonce n. Let 𝒢 be the σ-algebra of the request, of the oracle values outside ⋃D_n, and of the H_setup values. The setup values are 𝒢-measurable even when they are derived lazily (W6). Then R_n is a function of 𝒢 and of the oracles on D_n, and the R_n are independent given 𝒢. The proof is completeness.md's, word for word.

**Corollary 4.3** [proved]. If Pr[R_n | 𝒢] ≤ B < 1 for every n and every 𝒢-history, then Pr[P_256 aborts] ≤ Pr[Pow] + Pr[Pre] + B^256.

**Lemma 4.4 (covering)** [proved]. Write F_h for "chain_n reaches stage h with no proof-of-work failure", and S_h for the stage input it then holds. Then R_n is contained in the union of the following events.

| Event | Definition | Bound |
|---|---|---|
| X0 to X2 | rejection at L0, L1 or L2 | ρ_0, ρ_1, ρ_2 |
| X3 | F_3 and the L3 range test fails | π_3 |
| 𝔈_4 | F_4 and E(S_4) > E\*_4 | T_4in |
| 𝔛_4 | F_4, E(S_4) ≤ E\*_4, and all 4,096 L4 attempts rejected | T_4ex |
| 𝔈_5 | F_5, E(S_4) ≤ E\*_4, and S_5 ∉ 𝒮_5 | T_5in |
| 𝔛_5 | F_5, S_5 ∈ 𝒮_5, and all L5 attempts rejected | T_5ex |
| 𝔈_T | F_T, S_5 ∈ 𝒮_5, and E(S_T) > x_T | T_Tin |
| 𝔛_T | F_T, E(S_T) ≤ x_T, and all T attempts rejected | T_Tex |
| 𝔷 | a post-root Z or F event | δ |

Here 𝒮_5 = {E(S_5) ≤ E\*_5 and π_5(S_5) ≤ θ_5}. The quantity π_5(S_5) = Pr[G_5 and an L5 range failure | S_5] is taken over one L5 attempt.

*Proof.* Follow the chain stage by stage. A failure before L4 is X0 to X3. Otherwise F_4 holds.
- If E(S_4) > E\*_4, that is 𝔈_4. Otherwise, if L4 is exhausted, that is 𝔛_4.
- Otherwise F_5 holds. If S_5 ∉ 𝒮_5, that is 𝔈_5. Otherwise, if L5 is exhausted, that is 𝔛_5.
- Otherwise F_T holds. If E(S_T) > x_T, that is 𝔈_T. Otherwise, if T is exhausted, that is 𝔛_T.
- What remains is a completed chain, unless 𝔷 occurs. □

So Pr[R_n | 𝒢] ≤ B with

B = ρ_0 + ρ_1 + ρ_2 + π_3 + T_4in + T_4ex + T_5in + T_5ex + T_Tin + T_Tex + δ,

once each row's bound is proved for every n and every 𝒢-history (Sections 6 and 7).

## 5. Tools

**Lemma 5.1 (digit laws)** [cited, completeness.md Lemmas 6.1 and 6.2; Lean `offset/lean/OffsetDigits.lean`].
- For an even base b, any integer x and u uniform on [−b/2, b/2), write x + u = b·t + l.
  - (D1) l is uniform, with E l² = (b² + 2)/12.
  - (D2) E t² ≤ x²/b² + 1/4.
  - (D3) t ∈ {⌊x/b⌋, ⌊x/b⌋ + 1}.
- At L2, the two low digits (d_0, d_1) of y_2 are jointly uniform on [−8, 7]², and E t² ≤ z²/65,536 + 1/4.
- Consequence of D3 [proved, completeness.md Lemma 7.9]: Var(t² | x) ≤ (|x|/b + 1/2)², and t² − E[t² | x] ≤ 2|x|/b + 1.

**Lemma 5.2 (freshness)** [cited, completeness.md Lemma 6.3 and its consequences, as corrected by W2]. Condition on the σ-algebra of all oracle answers other than the ones named, never on "the history". Then the following hold.
- Each named answer is uniform and independent of every function of the other answers.
- In particular, given S_h and the fold-h masks:
  - the response offset u^(h) and the field cells of S_{h+1} are independent and uniform;
  - the field cells of S_{h+1} are drawn at T_h and E_h, before fold h's attempts, so they are common to all fold-h attempts and independent of them.
- **Binary cells.** The binary cells of S_3 are the negative-binary digits of v + u_H1, H_1 v̂_1 + u_H2, B x + u_F1 and F_1 û_1 + u_F2 (soundness.md 1.2). Each image is offset by a fresh uniform answer at its own tag. So the four image vectors are jointly uniform on Z_q^768 and independent of every other cell of S_3.

**Lemma 5.3 (first admitted)** [proved]. Fix a retry stage h ∈ {L4, L5, T}. Condition on a σ-algebra 𝒜 that fixes S_h and the field cells of S_{h+1}. Suppose the K = 4,096 attempt outcomes ω_1, ..., ω_K are i.i.d. given 𝒜, and each is admitted with probability p > 0. Let k\* be the first admitted index. Then for every measurable f ≥ 0,

E[f(ω_{k\*})·1{k\* exists} | 𝒜] = E_1[f·1_adm]·(1 − (1 − p)^K)/p ≤ E_1[f·1_adm]/p, and Pr[no admitted attempt | 𝒜] = (1 − p)^K ≤ e^{−Kp}.

E_1 is the law of one attempt.

*Proof.* Pr[k\* = k and ω_k ∈ ·] = (1 − p)^{k−1}·E_1[1_adm·1{· }]. Sum the geometric series. □

**Hypotheses hold** [proved].
- Each attempt absorbs its nonce before its masks, proof of work and response offset. So its answers are at inputs no other attempt queries.
- By Lemma 5.2 the outcomes are i.i.d. given 𝒜. The outcome of an attempt is a fixed function of S_h and its own answers.
- A proof-of-work failure is charged to Pow.

**Ratio form.** Let A'_h be the event that the attempt passes every test that does not read u^(h), namely the pool and the cap. Then adm ⊆ A'_h, and under E_1 given A'_h the offset u^(h) is still uniform (completeness.md Lemma 6.4). Hence

E[f(ω_{k\*})·1{k\* exists}] ≤ (Pr_1[A'_h]/p)·sup E_1[f | A'_h, S_h, masks].

**Lemma 5.4 (H-plane concentration at L4 entry)** [proved under L]. Fix n and a 𝒢-history. Assume S_2 is legal. Then for all positive δ_F, δ_t, s and q,

Pr[F_4 and E(S_4) > E\*_4 | 𝒢] ≤ TV + tail_LF(δ_F) + V_t/(V_t + δ_t²) + V_X/(V_X + (1024 s)²) + E_Q/(1024 q),

where

E\*_4 = μ_U + μ_F + 43,008 + 28,672 + D/1024 + δ_F + δ_t + s + q.

The constants are defined in the proof and evaluated in Section 8.

*Proof.*

**Step 0: reduction.** L2 and L3 have no cap and no pool, so A'_2 and A'_3 are the sure event. Apply completeness.md Lemma 6.4 at h = 3 and h = 2. Then Pr[F_4 and E(S_4) > E\*_4] ≤ Pr[F_2 and E^ext(S_4) > E\*_4]. E^ext is the extended energy, with unbounded top digits and no L2 or L3 test conditioned on.
- From here on, condition on the σ-algebra of all answers except chain_n's L2 and L3 masks, the offsets u^(2) and u^(3), and the T_2, E_2, T_3 and E_3 offsets.
- On F_2, S_2 is legal.

**Step 1: split.** E(S_4) = U + Φ_4 + Bin_4 + H.
- U = Σ_i w_i l_i² over the low digits of y_3 = z_3 + u^(3).
- H = Σ_i w_i t_i² over the top digits of y_3. There are 65,536 coordinates in 512 planes, Σ w = 114,688 and Σ w² = 212,992.
- Φ_4 is the energy of the 108·128 offset field cells of S_4, with 7 base-32 digits each. All digits of a coefficient share its weight (L).
- Bin_4 ≤ 192·224 = 43,008 covers the 192 binary planes, whose digits lie in {−1, 0}.
- U and H are dependent. They are bounded separately and joined by a union bound.

**Step 2: fresh part.**
- By D1, each l_i is uniform on [−16, 15] whatever z_3 is, and independent across i.
- The field coefficients are independent, each with the exact digit law of a uniform element of Z_q (`budget.field_stats(32, 7)`).
- So U + Φ_4 is a sum of independent units. Its mean is μ_U + μ_F with μ_U = 114,688·85.5 and μ_F = 108·224·E f_32. Its variance is V_LF = 212,992·Var(l²) + 108·416·Var(f_32).
- Each centered unit is at most M_LF = max(2(256 − 85.5), 2(max f_32 − E f_32)).
- Bernstein's inequality [cited, Boucheron, Lugosi and Massart 2013, Corollary 2.11] gives Pr[U + Φ_4 > μ_U + μ_F + δ_F] ≤ tail_LF(δ_F) = min(Cantelli, Bernstein) (`chain.upper_tail`).

**Step 3: top digits given z_3.**
- By D2, E[H | z_3] ≤ ‖z_3‖²_w/1024 + 114,688/4, where ‖z‖²_w = Σ_i w_i z_i².
- The t_i are independent given z_3. By Lemma 5.1, Var(H | z_3) ≤ Σ w_i²(|z_i|/32 + 1/2)². Since w² ≤ 2w and Σ w|z| ≤ (114,688·‖z‖²_w)^{1/2}, this is at most 2(‖z_3‖²_w/1024 + (114,688‖z_3‖²_w)^{1/2}/32 + 28,672).
- Taking expectations, with Jensen for the square root and E‖z_3‖²_w ≤ D + E_Q from Step 5, gives Var(H − E[H | z_3]) ≤ V_t.
- Cantelli bounds Pr[H − E[H | z_3] > δ_t] by V_t/(V_t + δ_t²).

**Step 4: coupling.**
- The 330·128 field coefficients of S_3 are uniform on Z_q. Their 8 base-16 digits are uniform on a set of q tuples inside [−8, 7]^8, a set of size 2^32. The window is checked in `field_tv`.
- Couple each coefficient's digit vector with an independent uniform vector on [−8, 7]^8. The two differ with probability at most (2^32 − q)/2^32 = 99/2^32.
- Under the coupled law, every event changes probability by at most TV = 42,240·99/2^32.
- Under that law, the low digits of y_2 (Lemma 5.1) and the field digits of S_3 are i.i.d. uniform on [−8, 7]. Write ξ for these digits minus their mean −1/2. Each has variance σ² = 85/4 and fourth moment 12937/16 ≤ 3σ⁴ (v2.log).
- The binary cells are independent of ξ and of the top digits τ of y_2 (Lemma 5.2). From here on, condition on them as well.

**Step 5: the norm of z_3.**
- By L, z_3[e] = Σ_{r<12} c_r·Pack(S_3[r, e]) for each of 512 positions e.
- **Column contents.**
  - Rows 0 to 5 hold digit (2r + e) mod 3 of y_2 element ⌊(512r + e)/3⌋. These are six distinct elements: four low cells (ξ) and two top cells.
  - Rows 6 to 10 hold field digits (ξ).
  - Row 11 holds a field digit for e < 80 (ξ), a binary digit for 80 ≤ e < 272, and zero above.
  - So m_e, the number of ξ rows of column e, is 10 for e < 80 and 9 otherwise. Σ m_e = 4,688 and Σ m_e² = 42,992.
- **Split.** Write z_3[e] = B_e ξ_e + b_e.
  - B_e ξ_e = Σ_{r ξ-row} c_r Pack(ξ_{r,e}).
  - b_e collects the means −1/2 of the ξ cells, the top cells τ and the binary cells.
  - Then ‖z_3‖²_w = Ξ + 2Σ_e T_e + Q, with Ξ = Σ_e ‖B_e ξ_e‖²_w, T_e = ⟨B_e ξ_e, b_e⟩_w and Q = Σ_e ‖b_e‖²_w.
- **(5a) Exact mean of Ξ.** Fix the masks.
  - The physical coordinates of Pack(ξ) are uncorrelated, with variance ω_x σ². The two halves of a pair have covariance σ² − σ² = 0.
  - So E‖B_e ξ_e‖²_w = σ² Σ_r Σ_{j ∈ supp c_r} A_j with A_j = Σ_k w_k ω_{(k−j) mod 128}.
  - Under L, A_j = 392 for every j: every 16-block of consecutive positions holds exactly 4 multiples of 4. This is asserted over all 128 shifts in v2.log.
  - Each support has 31 elements, so E[Ξ | masks] = D = 31·392·σ²·4,688 for **every** mask.
- **(5b) Variance of Ξ.**
  - The ξ cells are independent given the masks. Ξ_e is a quadratic form ξ_eᵀ M_e ξ_e in i.i.d. centered platykurtic entries.
  - So Var(Ξ_e | masks) ≤ 2σ⁴ tr(M_e²) = 2σ⁴ ‖K_e‖_F². Here K_e = Σ_{r ξ-row} K_r with K_r = W^{1/2} C_r Ω C_rᵀ W^{1/2}, using P Pᵀ = Ω for the packing map P.
  - Average over the masks. The rows are independent with fair signs independent of the support (completeness.md 2.3), so E K_r = diag(d_k) with d_k = w_k Σ_x ω_x π_{k−x}.
  - E‖K_r‖_F² ≤ Σ_k w_k²·62·Σ_x ω_x π_{k−x} + 4·Σ_x ω_x²·(930 + 30).
    - Diagonal: Σ_x ω_x [k − x ∈ S] ≤ 62.
    - Off-diagonal: products of distinct sign pairs are uncorrelated, except that shift 64 pairs x with x + 64 and at most doubles. E|S|(|S| − 1) = 930, and E#{a ∈ S : a + 64 ∈ S} ≤ 30.
  - Hence Var(Ξ) = E Var(Ξ | masks) ≤ 2σ⁴ Σ_e (m_e·E‖K_1‖_F² + m_e(m_e − 1)·Σ_k d_k²). This uses E[Ξ | masks] = D for every mask.
- **(5c) Cross term.**
  - Given the masks, the binary cells and the top cells of column e, ξ_e is centered and independent, so E T_e = 0.
  - E[T_e²] ≤ σ² ‖K_e‖_op E‖b_e‖²_w, with ‖K_e‖_op ≤ 4·31²·m_e because ‖C_r‖_op ≤ ‖c_r‖_1 = 31 and w, ω ≤ 2.
  - T_e and T_{e'} are independent unless columns e and e' hold digits of a common y_2 element. An element's three digits occupy consecutive cells, so this needs cyclic distance at most 2, and |N(e)| ≤ 5 (computed in v2.log).
  - By Cauchy–Schwarz on the dependent pairs, E(Σ_e T_e)² ≤ Σ_e |N(e)| E T_e² ≤ σ²·max_e(|N(e)|·3,844·m_e)·E_Q.
- **(5d) Remainder.**
  - With the masks independent of b, cross-row terms vanish, and E_c ‖c Pack v‖²_w ≤ W\*·‖Pack v‖². Here W\* = max_x Σ_k w_k π_{(k−x)} = 54.407603 (`budget.WSTAR`).
  - The mean cells give 4,688·56. The top cells give 1,024·224·(E z_2²/65,536 + 1/4), with E z_{2,i}² ≤ 30·256·(sum of the 56 largest π_k) = 105,744.44 for every legal S_2 (completeness.md Lemma 7.3). The binary cells give 192·224.
  - So E Q ≤ E_Q = W\*·(262,528 + 427,449.5 + 43,008).
- **(5e) Assemble.** X = Ξ − D + 2ΣT has E X = 0 and E X² ≤ V_X = (Var(Ξ)^{1/2} + 2(E(ΣT)²)^{1/2})² by Minkowski. Also E‖z_3‖²_w ≤ D + E_Q.

**Step 6: union.**
- Under the coupled law, H > 28,672 + δ_t + D/1024 + s + q forces one of three events.
  - H − E[H | z_3] > δ_t.
  - X > 1024 s. Cantelli bounds this by V_X/(V_X + (1024 s)²).
  - Q > 1024 q. Markov bounds this by E_Q/(1024 q).
- Add the fresh part of Step 2 and Bin_4 ≤ 43,008, then the coupling cost TV. □

**Sampled check (not a proof step)** [sampled, `completeness-v2/sim_h.py`, 120 samples, uniform supports instead of the colex law].
- Mean Ξ is 1,210,201,358, with standard deviation 6,879,488. D = 1,210,582,240, and the difference is 0.6 standard errors.
- The sampled standard deviation of Ξ, 6.88M, is below the bound 7.42M.
- Mean ‖z_3‖²_w is 1,247,935,865 (standard deviation 13.8M), below the proved 1,250,462,226. The proved sd(X) bound is 32.9M.

## 6. Stage bounds before L4 (carried over)

All bounds hold for every n and every 𝒢-history.
- **ρ_0 = 0.0032792826 and ρ_1 = 1.5·10^-9** [cited, completeness.md 7.1: `carry/argument.md` lines 31 to 37 and 51, `ledger.md` rows X0 and X1].
- **ρ_2 = 1712285877/(2·10^11) = 0.008561429** [proved, completeness.md Lemma 7.2, given the cited row bound].
- **π_3 ≤ 0.119194** [proved under L, hr.md Theorem 3.6, `hr/l3.log`]. v2.py reads it through `finish.read_logs`, which adds 10^-6 to the printed value.

## 7. Stage bounds with retries

Constants are in Section 8. Each line is proved for every n and every 𝒢-history.

**7.1 L4 entry.** Pr[𝔈_4] ≤ T_4in by Lemma 5.4.

**7.2 L4 exhaustion** [proved].
- On 𝔛_4's conditioning, S_4 is legal, because L3's range test passed, and E(S_4) ≤ E\*_4.
- One attempt is admitted with probability p ≥ Pr[G_4 and ‖z_4‖² ≤ cap_L4] − Pr[G_4 and a range failure].
  - The first term is at least a_4 = g_8(1 − 31E\*_4/cap_L4), by Markov with the identity on I.
  - The second is at most ε(E\*_4), by the orbit.md encoding charge with its offset port. That charge is nondecreasing in E (completeness.md Lemma 7.6) [cited and proved].
- Lemma 5.3 then gives T_4ex = exp(−4096(a_4 − ε(E\*_4))).

**7.3 Selection ratio at L4** [proved].
- Let x = Pr_1[G_4 and cap passes | S_4] ≥ a_4.
- Then Pr_1[A'_4] ≤ x + (1 − g_8) and p ≥ x − ε(E\*_4).
- (x + 1 − g_8)/(x − ε) decreases in x, so Pr_1[A'_4]/p ≤ r̄_4 = (a_4 + 1 − g_8)/(a_4 − ε(E\*_4)).

**7.4 L5 entry** [proved]. Pr[𝔈_5] ≤ T_5in = r̄_4·tail_5(E\*_5 − μ_5) + (r̄_4·even + odd)/θ_5. The two terms come from the energy and the range state.
- **Energy.** Apply Lemma 5.3 in ratio form with f = 1{E(S_5) > E\*_5}.
  - Under A'_4, ‖z_4‖² ≤ cap_L4, and u^(4) and the field cells of S_5 are fresh.
  - completeness.md Lemma 7.9, rerun at level 5 under L, then applies. Its units are 32,768 response units w_i(l_i² + t_i²) and 8,192 field units with 6 base-64 digits.
  - Mean μ_5 = 57,344·341.5 + 14,336 + 64·224·E f_64 + 2·cap_L4/4096.
  - Variance V_5 = ((256·416)^{1/2}((Var l²)^{1/2} + 1/2) + 2 cap_L4^{1/2}/64)² + 64·416·Var f_64.
  - Unit bound M_5 = max(2(1024 − 341.5) + 2(2 cap_L4^{1/2}/64 + 1), 2(max f_64 − E f_64)).
  - So the selected S_5 has E(S_5) > E\*_5 with probability at most r̄_4·tail_5(E\*_5 − μ_5).
- **Range state.** π_5(S_5) ≤ π^even(S_5) + π^odd(S_5), by a union bound over the even and odd positions of S_5 (L).
  - **Even.** hr.md Lemma 4.1 bounds E π^even ≤ even = 0.017913084. Its cells are the low digits of y_4 and fresh field digits, under A'_4 with u^(4) uniform, for every S_4 and c_4. Lemma 5.3 in ratio form, with f = π^even ≥ 0, gives E[π^even(selected S_5)] ≤ r̄_4·even.
  - **Odd.** hr.md Lemma 4.2 needs only ‖z_4‖² ≤ cap_L4 and |s| ≤ 64 in the top cells. Both hold on every admitted attempt. It averages only over the odd field rows, which are fresh and untouched by selection, and over the L5 attempt. So E[π^odd(selected S_5)] ≤ odd(cap_L4), from `finish.odd_worst` at cap_L4 = 776,026,197.
  - Markov over the state gives Pr[π_5(selected S_5) > θ_5] ≤ (r̄_4·even + odd)/θ_5.
- **Cap.** E(S_5) is the extended energy, so no L4 range condition is needed. On F_5, S_5 is legal.

**7.5 L5 exhaustion** [proved].
- On S_5 ∈ 𝒮_5, one L5 attempt is admitted with probability at least g_7(1 − 31E\*_5/cap_L5) − θ_5 = p_5min. The first term is Markov on G_5; the second is the range state.
- Lemma 5.3 gives T_5ex = exp(−4096·p_5min).

**7.6 T entry** [proved]. Apply Lemma 5.3 in ratio form at L5, with Pr_1[A'_5] ≤ 1 and p ≥ p_5min on 𝒮_5.
- Under A'_5, ‖z_5‖² ≤ cap_L5. The field cells of S_T (T_5 and E_5) are fresh, and so is u^(5).
- completeness.md Lemma 7.9 under L gives m\* = 28,672·341.5 + 7,168 + 63·224·E f_64 + 2·cap_L5/4096, together with V_T and M_T.
- So T_Tin = tail_T(x_T − m\*)/p_5min.

**7.7 T exhaustion** [proved, completeness.md Lemmas 7.8 and 7.10]. On F_T, S_T is legal, and cap_T ≤ 49,152². Each T attempt on G_T is accepted if and only if ‖z_T‖² ≤ cap_T, so T_Tex = exp(−4096·g_5(1 − 31x_T/cap_T)). The script asserts the payload bound of Lemma 7.8 at cap_T (`chain.lemma_t_threshold`).

**7.8 Small terms** [cited and proved].
- **δ.** δ = 94/q^4 + 2^-141 per chain (Z and F).
- **ε_pow.** ε_pow ≤ 6,419,200·e^-128 = 2^-162.051. Each search fails with probability at most e^-128 (cited, `ledger.md` line 159).
- **ε_Z and ε_F.** ε_Z = 94/q^4 = 2^-121.445 (cited, `ledger.md` row Z) and ε_F = 2^-141 (H_F) before the loop.

**Theorem 7.9** [proved, given the premises of the verdict line]. Under C1 and P_256, for every admitted request,

Pr[P_256 aborts] ≤ B^256 + ε_pow + ε_Z + ε_F < 2^-121.4454, with B ≤ 0.451487606.

*Proof.* Lemma 4.4 and Sections 6 and 7 bound each row. Corollary 4.3 and the numbers of Section 8 finish the proof. □

## 8. Numeric appendix (configuration C1, from `completeness-v2/v2.log`)

**Parameters** (chosen by a float search, then evaluated exactly): δ_F = 192,871, δ_t = 37,656, s = 254,883, q = 567,090, δ_5 = 572,607, θ_5 = 0.126110 and x_T = 36,098,785.

| Quantity | Value | Source |
|---|---:|---|
| σ², fourth moment of a centered digit | 85/4, 12937/16 ≤ 21675/16 | proved |
| A_j for all shifts | 392 | proved under L |
| m_e; Σ m_e; Σ m_e²; max \|N(e)\| | {9, 10}; 4,688; 42,992; 5 | proved under L |
| TV of the coupling | 9.736419·10^-4 | proved |
| D; D/1024 | 1,210,582,240; 1,182,209.2 | proved |
| E z_{2,i}² | ≤ 105,744.440 | completeness.md Lemma 7.3 |
| E_Q; E_Q/1024 | 39,879,986.0; 38,945.3 | proved |
| E‖K_r‖²_F; Σ d_k² | ≤ 2,996,656; 1,224,329.3 | proved |
| Var(Ξ); its sd/1024 | ≤ 5.5041·10^13; 7,245.1 | proved |
| E(ΣT)²; 2·sd/1024 | ≤ 1.6288·10^14; 24,926.6 | proved |
| V_X; sd/1024 | ≤ 1.0853·10^15; 32,171.7 | proved |
| V_t; its sd | ≤ 3,248,122.9; 1,802.3 | proved |
| μ_U; μ_F; V_LF (sd); M_LF | 9,805,824; 12,446,784.234; 2,838,639,496 (53,279); 2,051 | proved |
| E\*_4 (cap_L4/31) | 24,558,997.5 (25,033,103.1) | proved |
| ε(E\*_4); a_4; p_4 | 0.000157056; 0.018801711; ≥ 0.018644655 | cited charge, proved |
| r̄_4 | ≤ 1.397642700 | proved |
| μ_5; V_5 (sd); M_5 | 44,476,455.5; 22,595,696,813 (150,319); 6,830 | proved |
| E\*_5; tail_5 | 45,049,062.5; 1.049·10^-3 | proved |
| even; odd(cap_L4) | 0.017913084; 0.003845529 | hr.md Lemmas 4.1 and 4.2 |
| x_5 = g_7(1 − 31E\*_5/cap_L5); p_5min | 0.127995951; 0.001885951 | proved |
| m\*; V_T (sd); M_T | 34,698,785.0; 17,413,516,453 (131,960); 6,830 | proved |
| x_T; tail_T | 36,098,785 (10.61 sd above m\*); 2.189·10^-21 | proved |

**Terms of B**, rounded up on a 10^-12 grid:

| Term | Value | Status |
|---|---:|---|
| ρ_0 | 0.003279283 | cited |
| ρ_1 | 0.0000000015 | cited |
| ρ_2 | 0.008561430 | proved (cited row bound) |
| π_3 | 0.119194 | proved under L (hr.md) |
| T_4in | 0.089525292 | proved under L. Parts: TV 0.000974, fresh 0.001908, top 0.002285, X 0.015682, Q 0.068676 |
| T_4ex | 6.8·10^-34 | proved (cited g_8 and ε) |
| T_5in, energy | 0.001466622 | proved |
| T_5in, range state | 0.229019266 | proved under L (hr.md even and odd) |
| T_5ex | 0.000441712 | proved (cited g_7) |
| T_Tin | 1.2·10^-18 | proved |
| T_Tex | 3.9·10^-26 | proved (cited g_5) |
| δ | 2.8·10^-37 | cited and H_F |
| **B** | **≤ 0.451487606** | |

- B^256 ≤ 2^-293.694.
- The smallest N with B^N ≤ 2^-128 is 112.
- The final sum of four powers of two is below 2^-121.4454 [float sum; each term is an upper bound].

## 9. Sensitivity (proved, same script)

| Configuration (73,231 bytes each) | B | B^256 | smallest N for 2^-128 |
|---|---:|---:|---:|
| **C1: L4 published, L5×1.1, T published** | 0.451488 | 2^-293.7 | 112 |
| L4×1.02, L5×1.1, T published | 0.415764 | 2^-324.1 | 102 |
| L4 published, L5×1.116 (largest at key 2^44), T published | 0.430865 | 2^-311.0 | 106 |
| all published | 0.900862 | 2^-38.6 | 850 |

- **All published.** The theorem holds, but only with the weak bound Pr[abort] < 2^-38.55 at N = 256. The L5 state term reaches 0.635 because x_5 ≈ 0.044 at the published L5 cap. Reaching 2^-121.44 at published caps would need N ≥ 850, about 2^43.35 hashes.
- **C1** is the cheapest configuration that keeps the published bytes and the version 1 target at N = 256. It changes one cap within its key.
- **Dominant loss.** The largest term is the L5 range state (0.229). It is a Markov bound over S_5 on a first-moment input. That is the next lever if room is needed, for example for N = 128.

## 10. Measurements against the proved bounds

These are [measured] runs from `runs/results.tsv`: 58 distinct nonzero transcripts, 237,568 attempts per stage. They are of the **un-offset published prover**, so they are indicative only (v2.log).

| Proved quantity | Proved | Measured | Agrees |
|---|---:|---:|---|
| E(S_4) of the kept attempt ≤ E\*_4 except w.p. T_4in | 24,558,997 | max 23,579,894; any admitted L3 attempt 23,739,343 | yes |
| E(S_5) of the kept attempt ≤ E\*_5 except w.p. T_5in | 45,049,062 | kept max 44,766,166 | yes |
| one L4 attempt has E(S_5) > E\*_5 w.p. ≤ 1.05·10^-3 | expected at most 249 of 237,568 under F' | 2 transcripts (`dig64_pt_zero*`, `ext_seed4`) have some admitted attempt above, max 45,114,100 | consistent |
| E(S_T) of the kept attempt ≤ x_T except w.p. T_Tin | 36,098,785 | max 34,913,565; any admitted L5 attempt 34,991,953 | yes |
| E[E(S_4)] ≤ 23,545,442.8 | | mean of per-run means 23,426,756 | yes |
| E[E(S_5)] ≤ μ_5 = 44,476,455.5 | | mean of per-run means 44,393,409 | yes |
| E[E(S_T)] ≤ m\* = 34,698,785.0 | | mean of per-run means 34,513,011 | yes |
| L3 range, one attempt ≤ π_3 | 0.119194 | max 325/4,096 = 0.0793 | yes |
| L5 range, one attempt ≤ even + odd | 0.021759 | 22/237,568 = 9.3·10^-5 | yes |
| one attempt admitted ≥ p_4, p_5min, g_5(1 − 31x_T/cap_T) | 0.0186, 0.0019, 0.0143 | lowest rates 1.0, 0.9993, 1.0; no cap rejection | yes |

**Per-run means above the mean bounds.** The largest per-run means exceed the mean bounds.
- S_4 by 24,151, which is 0.61 sd of the per-run field draw (39,822).
- S_5 by 245,450, which is 2.20 sd (111,526).
- S_T by 45,047, which is 0.41 sd (110,651).

This does not contradict the bounds. A per-run mean averages over the attempts of one stage, but the field cells of S_{h+1} are drawn once per stage (Lemma 5.2), so each run holds a single field draw. The mean bounds average over that draw. One of the two transcripts with an attempt above E\*_5 is the one with the largest S_5 mean.

## 11. Referee section against this note

- **R1. Does E[Ξ] = D depend on the colex law?** No. It holds for every mask with 31 nonzero ±1 entries, because A_j = 392 for every shift. The colex law enters only through the variance (π_k and fair signs) and through W\*.
- **R2. Low and top digits of one y_2 element are dependent.** Within a column, the four low cells and the two top cells belong to six distinct elements, so E T_e = 0 holds. Across columns, the dependence is confined to cyclic distance 2. Step 5c charges it by Cauchy–Schwarz with |N(e)| ≤ 5.
- **R3. The binary cells are digits of images of the field cells.** Each image is offset by a fresh uniform answer at its own tag (u_F1, u_F2, u_H1, u_H2). So the images are uniform and independent of the field cells (Lemma 5.2), and Step 4 conditions on them. Without the offsets this step would fail.
- **R4. The S_3 field digits are not exactly independent.** Step 4 couples them at cost 9.74·10^-4. The S_4 and S_5 field cells are not coupled; their exact laws are used.
- **R5. Selection biases u^(4) and u^(5).** Every use of the selected attempt goes through Lemma 5.3 in ratio form. The field cells of the next witness are drawn before the attempts.
  - The odd L5 bound is used without the ratio. hr.md Lemma 4.2 needs only cap and legality, which every admitted attempt has, and it averages only over cells drawn before the attempts.
  - I checked that this average is not over u^(4): the top cells enter through their worst case.
- **R6. Is r̄_4 legitimate when x is unknown?** Yes, by monotonicity in x, and x ≥ a_4 on the good set.
- **R7. The Markov bound over the S_5 state is the weakest step.** It is valid, but it costs 0.229. If hr.md's even and odd bounds held for every S_5 (quenched), the state term would vanish. The L5 range would then only lower p_5 by about 0.022.
- **R8. Weight model.** Everything uses premise L, as hr.md does. Under the "free" model the fixed part of E(S_4) is about 11.2M (low digits) + 16.5M (field cells) > cap_L4/31 = 25.0M (completeness.md Lemma 7.5), so the L4 entry cannot close. L is therefore load-bearing. It is inferred from code and corroborated by dumps (hr.md Section 2, sampled). It is not proved.
- **R9. Worst-case operator norm.** ‖C_r‖_op ≤ 31 is used in Step 5c. A mask-averaged bound would shrink the cross term, which is 77% of sd(X). It was not needed.
- **R10. Markov on Q (0.0687) is the largest L4 term.** It is valid because Q ≥ 0. A second moment for Q over the masks would tighten it, but it was not attempted.
- **R11. Values read from logs.** π_3 and the even bound come from `hr/l3.log` and `hr/l5.log`, which annealed.c writes as hex floats bounding rationals. v2.py reads them through `finish.read_logs`, as hr.md does.
- **R12. The hash budget is not recounted.** P_256 has the same inner loops as completeness.md's P, so the counts are soundness-fprime.md's row N = 256. The chain's L4, L5 and T retries are retries P already makes.
- **R13. Two adjustments to Lemma 7.9 at level 5 under L.** These are Σ w² = 416 per plane, from L, and centered unit bounds, which the Bernstein hypothesis X − E X ≤ M permits. Both are exact.
- **R14. The measured prover is un-offset.** No measurement supports a proof step. The comparison only checks that no proved bound is contradicted (Section 10).
- **W1 to W6 from `referee-completeness.md`.**
  - W1: Section 3 states the Q_max premise for N = 256.
  - W2: Lemma 5.2 and Step 0 condition on the other answers.
  - W3: version 1's P1 table is superseded by Section 9.
  - W4: the S_4 field-cell sd is 39,822 under L, computed in v2.log.
  - W5: g_7 and g_5 are cited to orbit.md for k = 8, `l5.md` line 54 (L5 filter), `l5.md` line 70 (T), and `ledger.md` line 157 (pool 2^-79.65 and 2^-79.09).
  - W6: v2.py uses the exact field digit laws (`budget.field_stats`), so the exact per-digit maxima 85.5000020 and 341.5000079 are built in. H_setup is placed in 𝒢 (Lemma 4.2).

## 12. Not proved

1. **Premise L.** Inferred from code at revision 999b59f0 and corroborated by dumps (hr.md Section 2).
2. **H_F.** The decoder is not archived (`ledger.md` line 25).
3. **Model.** The random oracle with full-prefix keys and no sponge-collision term. H_off independent of H_FS (R2). A request chosen without oracle access (soundness.md F3).
4. **Cited, not re-verified here.**
   - ρ_0, ρ_1 and the L2 row bound (`carry/argument.md`).
   - g_k and the law on I (orbit.md, proof.md, annulus.md, `l5.md` lines 54 and 70, `ledger.md` line 157).
   - The encoding charge and its offset port (`budget.encoding_bound`).
   - The colex inclusion probabilities and fair independent signs (`range.md` H1 and H2, `budget.colex`).
   - The witness compositions (soundness.md 1.5, `l5.md`, `schedule/referee/D_notes.md`).
   - The Rice cost formula of Lemma 7.8 (`l5.md`).
   - The proof-of-work search range and its e^-128 (`ledger.md` line 159).
   - hr.md's π_3 and L5 even and odd bounds, which rest on L.
5. **Soundness of F'.** The response-offset rows, the shifted norm check, and admissibility with Q_max ≥ 2^41.62 and N bound in the digest (Section 3). The L5 ×1.1 cap is supported only by the planner's SIS bits (195.835, unchanged).
6. **Acceptance.** That the verifier accepts every completed run of F' is argued from the row equations (completeness.md Section 11, item 4).
7. **Tensor factor.** Whether the zero tensor-factor event exists in code. It is charged anyway.
8. **Bytes and cost.** 73,231 is the planner's estimate. No implementation of F' or P_256 exists. The worst case is 6,291,712 fold attempts.

## 13. Files

| Path | Content |
|---|---|
| `offset/completeness-v2.md` | this note |
| `offset/completeness-v2/v2.py` | every constant of Sections 3 and 5 to 10. It imports `budget/budget.py`, `completeness/chain.py` and `hr/finish.py`, read only. Run: `python3 -I v2.py > v2.log` |
| `offset/completeness-v2/v2.log` | its output (about 70 s) |
| `offset/completeness-v2/sim_h.py`, `sim_h.log` | sampled sanity check of Lemma 5.4 (120 samples, seed 1) |
| `offset/completeness-v2/planner/run.sh`, `*.tsv` | 6 planner runs at revision 999b59f0: caps, bytes, SIS bits |
