# Hypothesis H_R at the fp32 direct schedule

**Verdict: NOT PROVED.** The smallest remaining inequality is the L4 cap term:

π_4 = sup Pr[F_4 and G_4 and ‖z_4‖² > 791,546,721 | 𝒢] ≤ 0.445989.

- Proved here, given the layout premise L of Section 2:
  - π_3 ≤ 0.119194.
  - π_5 ≤ 0.022587.
- Best proved π_4:
  - 0.922438 under L. This is Markov with μ_4 = 23,553,290.
  - 1.152621 under the "free" weight model.
- Best proved sum: 1.064219 against the allowance 0.58777.
- The step that loses the room is the one-attempt Markov bound on ‖z_4‖² at L4. No lever on the kickoff's list closes it (Section 7).

Research note, 24 December 2026, for [completeness.md](completeness.md) Theorem 4.1 at C\* (caps L4 ×1.02, L5 ×4, T ×1.3; 73,822 bytes). Labels follow completeness.md.
- **proved** means proved here, with exact or upward-rounded arithmetic in `hr/`.
- **inferred** means read from code.
- **sampled** means a run on random or dumped inputs. Nothing sampled supports a proved claim.

## 1. Is the supremum needed?

**Answer.** The supremum over 𝒢 is needed. Section 4 already puts it there and nowhere else, so its definition is the weakest form that Corollary 5.3 accepts. No correction is needed.

1. **What the definition already does.** Section 4 defines π_h as sup over n and 𝒢 of Pr[· | 𝒢].
   - 𝒢 holds only the request and the oracle values at inputs without an L0 nonce.
   - Every offset, mask, field cell and response offset of chain_n is an answer in D_n (Lemma 5.2), so Pr[· | 𝒢] averages over all of them.
   - The definition is therefore already annealed over every cell with an offset, and over the masks.
2. **Why 𝒢 cannot be averaged.** Corollary 5.3 multiplies 4,096 conditionally independent chains, so it needs B ≥ Pr[R_n | 𝒢] for every 𝒢. An average over 𝒢 would bound E_𝒢 Pr[R_n | 𝒢]. Jensen gives E[X^4096] ≥ (E X)^4096, which is the wrong direction.
   - The only weaker form is a good set: B on a set 𝒢_good, with Pr[𝒢 ∉ 𝒢_good] added outside the power. Nothing below needs it.
3. **What the proofs take a supremum over.** These suprema are choices of proof, not of definition.
   - π_3 takes the supremum over legal S_2 (Section 3). S_2 holds un-offset quotient digits and the root commitment, so S_2 may be adversarial. Everything after S_2 is fresh given S_2 (Lemma 6.3), so the bound averages over it exactly.
   - π_5 averages exactly over the fresh cells. For the top digits of y_4, it uses only facts that hold on every history reaching L5: the L4 cap and the legality of those digits (Section 4).
4. **What "no good set is known" in Section 7 meant.** That remark was about quenched bounds over the stage inputs S_3 and S_5. The annealed form needs no good set at S_3 or S_5.

## 2. Layout premise L

This is inferred from code, Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719 at `/tmp/akita-w6/akita`. The dumps corroborate it (sampled).

**Code.**
- **Fold.** z[p] = Σ_r c_r · S[r·P + p], with rows = blocks (`decompose_fold_partitioned.rs`, `element_partitioned_decompose_fold`).
- **Packed digits.** The folds read the packed digits (`opening_and_flat.rs` and `recursive_kernels.rs` use `witness.committed.unwrap_or(&witness.logical)`).
- **Response planes.** Each response ring element becomes consecutive digit planes, aligned by coordinate (`fold.rs` `emit_z_planes`, `finalize.rs` `balanced_decompose_centered_i32_i8_into`). So cell n·depth + d is digit d of response element n.
- **Field cells.** The digit planes of each field ring element are contiguous (`witness_emission.rs` `emit_witness_e_planes`). All digits of one Z_q coefficient share its logical index.
- **Packing.** `pack_tensor_base_lift_i8_digits` (`field_reduction.rs:362`, mirrored by `range/gen_inputs.py`) has 32 single coordinates, [0,16) and [64,80). It also has 48 pairs (x, x′) holding (a+b, b−a), with x ∈ [16,64) and x′ = x+96, x+64 or x+32.

**Consequences used.**
- **S_3** has 12 rows of 512 positions, and cell n = 512r + e.
  - Rows 0–5 at position e are digit (2r+e) mod 3 of six distinct y_2 elements. That gives two top cells and four low cells, uniform on [−8,7].
  - Rows 6–10 are digit e mod 8 of distinct uniform Z_q coefficients.
  - Row 11 is the same kind of field cell for e < 80, binary for 80 ≤ e < 272, and zero above that.
- **S_5** has 7 rows of 128 positions.
  - Even p: rows 0–3 are low digits of y_4, uniform on [−32,31]. Rows 4–6 are field digits {0, 2, 4}.
  - Odd p: rows 0–3 are the top digits of the four z_4 elements m = 64r + (p−1)/2, and the odd positions partition the 256 elements. Rows 4–6 are field digits {1, 3, 5}.
- Premise L implies completeness.md's P1 and P2, so the "same" energies apply: μ_4 = 23,553,290 and P = 0.26203 at C\*.

**Dump check (sampled).** Script and log: `hr/dumpcheck/`, run on `dump_dense_s0`.
- The committed cells equal pack(logical cells) in all four stages: 5,904, 1,972, 896 and 634 cells.
- The cell kinds in S_3 follow the row pattern above.

## 3. π_3 ≤ 0.119194 (proved under L)

Fix a 𝒢-history, a position e and a coefficient k of z_3[e]. Write y = X + U + Y, where:
- X sums the offset rows (four low rows and five or six field rows);
- U = u^(3) is uniform on [−16,15];
- Y sums the two top rows, plus the binary row where there is one.

On F_3, S_2 is legal and the two top cells at e are legal. Legal S_2 means |s| ≤ 16 and ‖s‖² ≤ 14,336 per polynomial (Lemma 7.2).

**Lemma 3.1 (independence)** [proved from Lemma 6.3 and L].
- The low cells at e are digits of y_2 elements other than the two top elements. By Lemma 6.1, those digits are uniform and independent of z_2, of u^(2) at the other elements, and of each other.
- The field cells are fresh.
- The masks of different rows are independent.
- So, given the top cells, X + U is independent of Y, and X has an exact law.
- The L2 range test enters only through the legality of the two top cells. These cells belong to other elements, so the low digits stay unbiased.

**Lemma 3.2 (exact row law)** [proved].
- Take an offset row whose 128 logical digits are i.i.d. with law d. For coefficient k, the support index i hits physical coordinate x = k − i (mod 128). With fair signs, the row value has the law Sym(d)^{n_S} ∗ Sym(a+b)^{n_A} ∗ Sym(b−a)^{n_B} ∗ Sym(2d)^{n_2}.
  - n_S counts singles hit.
  - n_A and n_B count pair coordinates hit alone.
  - n_2 counts pairs hit twice: ε₁(a+b) + ε₂(b−a) has the law ½Sym(2b) + ½Sym(2a).
- `annealed.c` gets the law of (n_S, n_A, n_2) by a dynamic program over the 80 packing units. It does this for each k and each colex cylinder 0–7, with n_B = 31 − n_S − n_A − 2n_2.
- Cylinders 8–29 weigh 1.248·10⁻⁹. The event that one of the 12 masks draws one is charged once, at 1.497·10⁻⁸.
- The digit laws are exact: uniform for low digits, and `budget.field_stats(16, 8)` for field digits.

**Lemma 3.3 (hazard step)** [proved]. If X + U is independent of Y, then Pr[X+U+Y ≥ x] ≤ C⁺(h)·E e^{hY}, with C⁺(h) = sup_y Pr[X+U ≥ x−y]·e^{−hy}. The lower tail is bounded the same way, with E e^{−hY}.

**Lemma 3.4 (two top rows)** [proved]. For every legal S_2 and every h with 2γ″T < 1,

E e^{±hY_top} ≤ Ψ(h) = W²·exp(112γ + 208γ² − ½ log(1 − 2γ″T)).

*Proof.*
1. **Signs.** cosh x ≤ e^{x²/2} gives E_ε e^{h(cs)_k} ≤ exp(λΣ_{i∈supp} s²_{k−i}), with λ = h²/2.
2. **Supports.**
   - Use Maclaurin's inequality on each colex cylinder.
   - Use convexity, e^{λv} ≤ 1 + βv on [0, 256], with β = (e^{256λ} − 1)/256.
   - This gives W·e^{γ‖s‖²}, with γ = β·31/126, the largest kk/a of cylinders 0 and 1.
   - The surplus of the cylinders with a larger kk/a, and of their fixed indices, goes into W. That uses the legal top-cell energy ≤ 14,336.
3. **Rounding of y_2.** ‖s‖² = Σ_k w_k t_k², with t = z/256 + ξ, where ξ takes two values, has mean zero, and these values differ by 1 (Lemma 6.1).
   - Hoeffding's lemma on γw(t² − z²/65536) gives exp(56γ + 104γ²) per cell, times exp(γ″‖z_2[E]‖²).
   - Here γ″ = (γ + 2γ²)/32768, Σw = 224 and Σw² = 416.
4. **L2 signs.**
   - The pair (z_2[E₁], z_2[E₂]) is a Rademacher image Bε. Gaussian linearization gives E e^{γ″‖Bε‖²} ≤ Π_j (1 − 2γ″σ_j²)^{−1/2}.
   - Π(1 − a_j) ≥ 1 − Σa_j turns this into (1 − 2γ″·tr BᵀB)^{−1/2}.
   - tr BᵀB = 31·Σ‖s‖² ≤ T = 2·31·30·14,336.
   - Every coefficient is rounded up, and −½ log(1−x) uses its series with the geometric remainder (`mkparams.py`). □

**Lemma 3.5 (binary row)** [proved]. Take the worst case over legal binary cells, where |s| ≤ 2 on the a+b coordinates and |s| ≤ 1 elsewhere. Maclaurin's inequality per cylinder then gives Bin_k(h) = Σ_c w_c·Π_{fx} cosh(hM)·(mean_{i<a} cosh(hM_{k−i}))^{kk}.

**Theorem 3.6.** π_3 ≤ Σ_{e,k} min_h Ψ(h)·Bin_k(h)·(C⁺_{e,k}(h) + C⁻_{e,k}(h)) + 1.497·10⁻⁸ = 0.119194 [proved; `hr/l3.log`].

| Class | Positions | Sum of bounds |
|---|---:|---:|
| six field rows | 80 | 0.042247 |
| five field rows and binary | 192 | 0.035581 |
| five field rows | 240 | 0.041366 |

- The chosen h are 0.043, 0.046 and 0.047, with Ψ between 1.44 and 1.62 (`hr/mkparams.log`).
- With the top and binary rows set to 0, the same union is 0.072369. This is a reference, not a bound. The factor 1.65 between the two is the price of a legal-worst-case S_2.

## 4. π_5 ≤ 0.022587 (proved under L)

On G_5 the seven masks are i.i.d. uniform on I, and I is a subset of the signed shell with |I| ≥ (12/25)·|shell|. So any event of r rows has at most (25/12)^r times its shell probability.

**Lemma 4.1 (even positions) ≤ 0.017914** [proved].
- Lemma 6.4 drops the L4 range test.
- Every cell is then offset: low digits of y_4 (Lemma 6.1), and fresh field digits {0, 2, 4}.
- The exact law under the shell, with u^(5) uniform on [−32,31], gives at most 1.283717·10⁻⁸ per coefficient outside [−2080, 2015].
- Multiplying by (25/12)⁷ = 170.338 and by 64·128 coefficients gives the bound (`hr/l5.log`).

**Lemma 4.2 (odd positions) ≤ 0.004674** [proved]. Keep F_5, which gives two facts.
- The cap gives Σ_p Z_p ≤ 791,546,721, where Z_p is the energy of the four z_4 elements under position p.
- The L4 range gives |s| ≤ 64 in the top cells.

The proof has four steps.
1. **Top energy.** |t| ≤ |z|/64 + 1. Minkowski's inequality then bounds the top energy E_p of position p by φ(Z_p) = (√(2Z_p)/64 + √896)².
2. **Top-row moment.** Given the top cells, Maclaurin's inequality and the chord cosh(hs) − 1 ≤ κ(h)s² (valid for |s| ≤ 64, with κ(h) = (cosh 64h − 1)/4096) give E_shell e^{hY} ≤ exp((31/128)κ(h)E_p).
3. **One position.** The three field rows plus u^(5) have an exact law, so Lemma 3.3 applies. One position fails with probability at most B(E_p) = min(1, min_h 128·170.338·K(h)·e^{(31/128)κ(h)E_p}), with K = C⁺ + C⁻ taken from `annealed.c`.
4. **Worst case over the split.** G = B∘φ is nondecreasing. So Σ_p G(Z_p) ≤ 64·G(Z₁) + cap·max_i G(Z_{i+1})/Z_i on a geometric grid (`finish.py`).
   - The worst case puts the whole cap under one position.
   - That position then fails with probability 4.35·10⁻³. □

Lemmas 4.1 and 4.2 give π_5 ≤ 0.022587 [`hr/finish.log`].

## 5. π_4: what is proved, and what is missing

**Lemma 5.1 (Markov)** [proved; Lemma 7.5 and the isotropy of I]. π_4 ≤ 31·E[1{F_4}E(S_4)]/cap_L4.
- Under L this is 0.922438.
- Under "free" it is 1.152621.

The cap is only 8.4% above 31·μ_4 under L, and 22% below it under "free". With only the mean known, a two-point law attains Markov's bound. So the first moment alone cannot give anything better.

**Lemma 5.2 (variance on I)** [proved]. Fix S_4 and condition on G_4. For each row r, write the following, with ω over the 128 roots of X¹²⁸ + 1:
- λ_r(ω) = Σ_m |ŝ_{r,m}(ω)|²;
- λ̄_r = Σ_m ‖s_{r,m}‖²;
- μ_{rr′}(ω) = Σ_m conj(ŝ_{r,m}(ω))·ŝ_{r′,m}(ω).

Then

Var(‖z_4‖² | S_4) ≤ V(S_4) = (25/12)(1860/16256)·Σ_r Σ_ω (λ_r − λ̄_r)² + 4(31/128)²·Σ_{r<r′} Σ_ω |μ_{rr′}|².

*Proof.*
- Write ‖z_4‖² = Σ_r c_rᵀG_r c_r + 2Σ_{r<r′} c_rᵀH_{rr′}c_{r′}.
- The covariances between distinct terms vanish, by independence of the rows and by I = −I.
- A cross term has second moment (31/128)²‖H‖_F², by isotropy.
- A diagonal term has mean 31λ̄_r under both I and the shell. Its centered second moment is at most 25/12 times the shell value, and the shell value is 2·(31·30)/(128·127)·‖G_off‖_F².
- G and H are negacyclic and normal, so ‖G_off‖_F² = Σ_ω(λ − λ̄)² and ‖H‖_F² = Σ_ω|μ|². □

**Corollary 5.3.** For every x < cap/31,

π_4 ≤ Pr[F_4 and E(S_4) > x] + E[1{F_4}·V(S_4)]/(cap − 31x)².

The proof is Cantelli's inequality given S_4. This reduces the missing inequality to two facts about S_4.
1. **Concentration.** E(S_4) concentrates below cap/31 = 25,533,765.
   - The offset part is a sum of independent units, so Bernstein's inequality applies.
   - The top digits of y_3 need a variance bound for Σ w z_3².
2. **Spectral flatness.** E[V(S_4)] ≤ V\*. For example, take x = 24.5·10⁶ and Pr[E(S_4) > x] ≤ 0.01. Then V\* = 0.436·(32.05·10⁶)² = 4.5·10¹⁴ suffices.

A legal-worst-case S_4 cannot give either fact.
- |ŝ(ω)|² ≤ 64‖s‖², and this is tight, so V can be up to about 1,950·E(S_4)². That makes the standard deviation larger than the mean.
- Fact 2 needs the S_4 offset cells averaged exactly. It also needs the top digits of y_3 averaged through the L3 signs, with Khintchine's inequality, and S_3 averaged one level further down.

**Evidence (sampled, `hr/vardump.log`).** Six non-degenerate dumped S_4:
- The formula's shell variance matches Monte Carlo over 400 shell draws, with sd 6.36M from the formula against 6.17M to 6.84M.
- V(S_4) has sd 6.74M to 6.97M.
- Cantelli at the dumped input gives 0.0071 to 0.0122.

So the missing inequality appears to hold with about 9 times room on V. This is not a proof.

## 6. Proved bounds against sampled and measured values

| Quantity | Proved | Sampled exact (`range.md`) | Measured (real prover, un-offset) | Consistent |
|---|---:|---:|---:|---|
| π_3 | 0.119194 | 0.0762 to 0.0800 per input | ≤ 0.0793 per transcript | yes, above both |
| π_5 | 0.022587 | 0.0178 to 0.0189 (with α⁻⁷) | 22 in 241,664 = 9.1·10⁻⁵ | yes |
| π_4 | 0.922438 (L), 1.152621 (free) | Cantelli 0.0071 to 0.0122 on dumps | 0 in 966,656 | yes |

- No proved bound is below a measured rate.
- The L3 reference with the top rows set to 0 (0.0724) is below the sampled values, as it should be.

## 7. Levers

The room for π_4 is the allowance minus π_3 and π_5. The planner bytes come from `hr/planner/*.tsv` (`hr/planner/run.sh`), run at the revision above.

| Lever | Bytes (vs 73,231) | Room for π_4 | Proved π_4 | Closes? |
|---|---:|---:|---:|---|
| C\* as is, H_R allowance | 73,822 (+591) | 0.445989 | 0.922438 | no |
| C\* with P from premise L (0.26203) | 73,822 | 0.574762 | 0.922438 | no |
| 65,536 root phases (allowance 0.998646 − P) | about +0, probe cap ×16 | 0.4661 free, 0.5948 L | 0.922438 | no |
| L4 cap raise ×1.5 / ×2 | 74,723 (+1,492) | — | — | no: the planner replans |
| L4 cap raise ×2.5 to ×6 | 74,787 (+1,556) | — | — | no: the planner replans |
| More cells offset | 0 | unchanged | unchanged | no |
| Wider interval at L3 or L5 | not priced | unchanged | unchanged | no |

- **Cap raise.** Markov would need cap_L4 ≥ 1.27·10⁹ under L (×1.64) and 2.05·10⁹ under "free" (×2.64).
  - The planner then replans the recursive schedule. At ×1.5 the folds change, and at ×3 a sixth recursive fold appears. So S_4 and S_5 change shape, and none of these stage analyses transfer.
  - Even at a fixed shape the trade fails. The odd-position cap argument of Lemma 4.2 gives 0.17 at ×1.5 and 1 from ×2 on (`finish.log`), so Markov plus π_5 never drops below about 0.77.
- **More offsets.** Every non-response digit of S_3 to S_T is already offset. The top digits carry z, so they cannot be offset.
- **Wider interval.** A wider interval changes π_3 and π_5, not π_4.

**Cheapest route to closure: an analysis change at 0 bytes.** Prove the inequality of Corollary 5.3. Two other routes look possible but are unproved.
1. Credit the L4 retries that policy P already makes, so that chain_n keeps the first admitted L4 nonce, as it does at T.
   - Exhaustion then costs ≤ Pr[E(S_4) > x] + exp(−4096·g_8·(1 − 31x/cap − ε(x))).
   - It still needs E(S_4) concentrated below cap/31, with a much weaker variance than V.
   - The selected attempt biases the low digits of y_4 at up to 200 coordinates with |z_4| > 1984. Lemma 4.1 and μ_5 would need to absorb that, and they do not yet.
2. Prove the spectral flatness of S_4 directly (Corollary 5.3, fact 2).

## 8. Files

All paths are under `offset/hr/`.

| File | Role | Rounding |
|---|---|---|
| `mkparams.py`, `params.txt`, `mkparams.log` | colex cylinders, exact digit laws, Ψ(h), Bin_k(h), e^{±h} | smallest double ≥ the exact rational; 192-bit upward exp and cosh |
| `annealed.c`, `l3.log`, `l5.log` | count laws, row laws, convolutions, hazard constants | FE_UPWARD; only sums and products of nonnegative numbers |
| `finish.py`, `finish.log` | odd-position cap argument, totals, levers | exact rationals with upward exp, cosh and √ |
| `vardump.c`, `vardump.log` | sampled check of Lemma 5.2 on dumps | floating point (illustration only) |
| `dumpcheck/` | sampled check of premise L | integer |
| `planner/run.sh`, `planner/*.tsv` | L4 raises over C\* | planner output |

Reproduce:

```
python3 -I mkparams.py > params.txt 2> mkparams.log
cc -O2 -ffp-model=strict -o annealed annealed.c -lpthread -lm
./annealed l3 params.txt > l3.log
./annealed l5 params.txt > l5.log
python3 -I finish.py > finish.log
```

The whole run takes about 70 s.

## 9. Not proved, and premises

1. The L4 cap inequality of the verdict.
2. Premise L is read from code. The proved bounds on π_3 and π_5 use it, and so does the 0.922438 value of π_4.
3. The cited inputs are used as stated:
   - the I/A/O sandwich and isotropy (`orbit.md`);
   - the colex law and fair signs (`range.md` H1 and H2);
   - the legality of S_2 (Lemma 7.2);
   - Lemmas 6.1 to 6.4 of completeness.md.
