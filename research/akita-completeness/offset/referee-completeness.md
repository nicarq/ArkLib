# Referee report on `completeness.md` (offset prover, configuration C\*)

Referee note, 24 December 2026. I did not write the document, and I repaired nothing. H_R was out of scope because another worker is proving it. I edited no file outside `offset/referee-completeness/` and this report.

**Judgment.** Theorem 4.1 follows from H_R and H_F together with the model and cited premises that Section 11 lists. I found no error that changes P = 0.390794420, the allowance 0.58777, the final 2^-121.42 or the byte figure. The errors I found are in one statement of the conditioning, two auxiliary tables or explanations, one citation, and one omission from Section 11 (S2 admissibility under policy P). The headline names only H_R and H_F. The result also rests on the Section 11 items 5 and 7 premises (full-prefix oracle keys, code-read packing weights and witness layout, the Rice cost formula, the nonce, proof-of-work and mask order). Section 11 lists them, but the verdict line does not.

**Counts.** WRONG 6 (one an omission, one trivial), VERIFIED 8, NOT CHECKED 6.

## Scripts and logs

All of these are in `offset/referee-completeness/`.

- `chain.rerun.log` is `python3 -I completeness/chain.py` rerun. It is byte-identical to `completeness/chain.log` and took 14.1 s.
- `recompute.py` and `recompute.log` give an independent recomputation of the two largest terms of P. It uses its own digit laws (periodic counting), exact rationals, and upward enclosures. It does not import chain.py or budget.py.
- `check_tables.py` and `check_tables.log` hold the cheapest closing configuration per weight model, taken from chain.log, and the measured quantities from `runs/results.tsv`.
- `lean.rerun.log` is `bash lean-check.sh offset/lean/OffsetDigits.lean`, run from the archive root. The kickoff's `../lean-check.sh` path does not exist from there. The run exits 0 with no warnings, and its 11 axiom lines are identical to `lean/check.log`.

## Findings, most severe first

### W1. WRONG (omission): honest query count under policy P versus Q_max (S2)

- Section 2.6 (line 143) says "Backtracking across root phases does not affect soundness (soundness.md A6)". A6 says the opposite for the schedule. Backtracking "can push the honest query count past Q_max, which breaks the S2 admissibility of Definition 9.2". Its repair is to "cap the honest nonce probes globally and count the cap in Q_max [not proved]".
- The paper's Definition 9.2 (S2), at akita.txt lines 4011 to 4012, requires the worst-case honest H_FS query count, nonce probes included, to be at most Q_max. Line 4338 says "the schedule must fit the honest grind within Qmax".
- Policy P makes up to 2^45.61 proof-of-work hash evaluations plus 2^26.585 fold attempts of challenge queries. That is about 2^11.8 times the worst case of the sequential prover, which runs 7·4,096 attempts.
- Section 11 does not list "the probe cap fits Q_max". It also does not list the λ_FS cost if Q_max has to grow (195).
- This does not change the abort bound. It does decide whether F' under P is an admissible schedule with the published (λ_FS, Q_max).
- I did not find the schedule's Q_max value in the archive, so the numeric comparison is NOT CHECKED.

### W2. WRONG as stated: conditioning on "the history" (Lemma 7.3, Section 6 consequences, Lemmas 7.9 to 7.11)

- Lemma 7.3 conditions on "S_2 and the history". Lemma 7.9 fixes "a history through the L5 masks" and then averages over the level-5 field offsets.
- Those offsets (T_5 and E_5) are drawn before the L5 masks. At L4 and L5 the images B t̂ and D ê are sent raw (soundness.md 1.5, last bullet), so C_{W,5} and v_pub^(5) are absorbed before the L5 masks.
- Conditional on a transcript history that contains them, the t̂ and ê digits of S_T satisfy a linear constraint, so they are not independent and uniform.
- The repair is to condition on the σ-algebra of the other oracle answers, as Lemma 6.3 itself does. That is enough for every use:
  - F_5 and {‖z_5‖² ≤ ζ} are functions of S_5, of the L5 mask answer and of the L5 proof-of-work answers, none of which are T_5 or E_5 answers.
  - The mask answer is independent of the T_5 and E_5 answers even though its input contains C_{W,5}.
- No number changes. The lemma statements should say "given the other answers", not "given the history".

### W3. WRONG: sensitivity table, P1 row (lines 492 to 495)

- The table gives the cheapest closing configuration under P1 ("planes") as L5×2, T×1.2 at +402 bytes.
- chain.log lines 107 and 113 give L5×2, T×1.1 and L5×4, T×1.1 at **+206 bytes** with allowance **0.02384 > 0**. By the note's own rule that a negative allowance means no close, these close.
- Likewise the L5×4 row should be T×1.1 at +206, not T×1.3 at +591.
- The tiny allowance is below the H_R estimate of about 0.10, but the table says "cheapest closing". This row is sensitivity only and does not affect C\*.

### W4. WRONG (inferred explanation): the near-miss standard deviation (line 530)

- The note says the field-cell draw of S_4 "has a standard deviation of about 143,000 across transcripts".
- 142,065 is the across-transcript standard deviation of the per-transcript means (`check_tables.log`). That spread mixes different roots.
- The standard deviation of the S_4 field-cell energy itself is about 39,800 under "same" and at most 44,200 with w ≤ 2 (my computation, independent digits). l5.md measured 39,600 for all of E_4.
- The 143k figure matches l5.md's 145,100, which is the L5 deviation.
- Reason 2 (un-offset protocol) still makes the near miss irrelevant, so the conclusion stands. The number and attribution are wrong.

### W5. WRONG (citation): g_7 and g_5 cited to orbit.md lines 12 to 14 (line 78)

- orbit.md states g only for the 8 masks of L4.
- The k = 7 and k = 5 versions need two more facts:
  1. The same filter at L5 and T. l5.md line 54 states it for L5. For T it is implied by "five filtered masks" at l5.md line 70.
  2. Pool failure at most 2^-79 at L5 and T. ledger.md line 157 gives 2^-79.65 and 2^-79.09.
- The values are right. The citation is incomplete.

### W6. WRONG (trivial): "E d² ≤ 85.5" (line 318)

- The exact maxima are 85.5000020 (7 base-32 digits) and 341.5000079 (6 base-64 digits). These are from `recompute.log`.
- chain.py uses the exact maxima, so every total is right.
- Similarly, Lemma 5.2's "every query of chain_n after Y_0 lies in D_n" is false for setup values derived lazily. Section 2.2 omits H_setup. This is harmless because those values are 𝒢-measurable.

## Checklist

**1. Transfer (Section 5). VERIFIED in the stated model.**
- Inclusion. P reaches root phase n only if every earlier phase failed. P's first nonce at each later stage is chain_n's only attempt, and the T loops coincide. So chain success on ¬Pow implies that P outputs at phase n.
- P's in-stage retries, and Z or F events at non-chain attempts, occur only after chain_n is already rejected.
- Disjoint keys. The following carry no L0 nonce, are 𝒢-measurable, and are used only through sup-over-𝒢 bounds:
  - E_0 opening offsets (keyed before the L0 nonce, soundness.md 1.2);
  - pre-root once-only proof of work;
  - setup values;
  - pre-root field-challenge decodes.
- No Section 7 bound treats them as fresh. L0 and L1 are coefficient-only.
- T_1, E_1 and every later site key through the fold-0 nonce.
- Pow counts every search of P (102,707,200), including the non-chain ones.

**2. Freshness (Section 6). VERIFIED, with W2.**
- u^(h) is drawn after c_h, as an H_off answer at a key that holds this attempt's nonce, so it is independent of z_h and c_h.
- The field cells of S_{h+1} (T_h, E_h) are answers drawn before c_h, so they are independent of c_h as answers.
- Within a chain, no offset is reused across attempts. L1 to L5 make one attempt each. At T, S_T is held fixed across its 4,096 attempts and is never treated as fresh per attempt.

**3. Stage bounds (Section 7). VERIFIED.**
- `recompute.py` independently gives:
  - 1 − g_7 + 31μ_5/ζ = 0.355305679, with μ_5 = 56,354,242.20;
  - ρ_T' = 0.016202960, with m\* = 46,689,244.21, V = 81,988,203,604, M = 10,248, Bernstein 1.4537e-2 and retry 1.6660e-3;
  - with chain.log's ρ_2 and ε_enc, P = 0.390794420 and the allowance is 0.587778.
- Markov is applied to E[1{F_5}1{G_5}‖z_5‖²] ≤ 31μ_5. The Cantelli and Bernstein tails are applied to E(S_T) given z_5, with mean at most m\*, variance at most V, and one-sided units at most M. Bennett and Bernstein need only X_i ≤ b.
- Jensen for the concave ε is correct.
- The un-offset cells enter only through coefficient ranges (Section 7.1 and Lemma 7.2).
- The units are packed throughout:
  - E(S) = Σ w d² is separable, by (a+b)² + (a−b)² = 2a² + 2b²;
  - orbit's ε uses packed per-position energy;
  - the caps and Markov use packed ‖z‖².
- ρ_T' is sensitive to m\*. Adding 100,000 energy units to m\* raises it to 0.038.

**4. Cited constants. VERIFIED for the three that P depends on most.**
- g_7 and λ = 31/128 on I (orbit.md lines 12 to 16; W5 for k = 7 and 5). These depend on neither the inputs nor the caps.
- The L2 row bound (carry/argument.md lines 39 to 45). It needs packed |s| ≤ 16 and ‖s‖² ≤ 14,336. F' does not offset y_1 and keeps every base-16 alphabet, so S_2 still satisfies it.
- ρ_0 (carry/argument.md lines 31 to 37, coefficient-only). L0 is unchanged.
- I also checked the encoding-charge port (`budget.encoding_bound(True)`). It averages the shifted thresholds (2016 − u, 1968 − u) and (2081 + u, 2032 + u), which is valid because u is independent of z and z is symmetric. Its hypotheses (legal S_4 with row 7 binary or zero, digits in [−16, 15]) hold under F'.

**5. Numeric appendix. VERIFIED.**
- The chain.py rerun is byte-identical.
- The planner gives 73,822 bytes, and SIS 173.840, 173.575 and 195.835 at fold 3, fold 4 and terminal, with minimum 169.070 (`planner/L4x1.02_L5x4_Tx1.3.tsv` lines 2 and 14 to 21).
- The caps equal 1.02, 4 and 1.3 times the published values. All 17 runs keep z_payload_bytes at 24,576.

**6. Sanity against measurement. VERIFIED. No proved bound is below a measured rate.**

| Quantity | Measured | Proved |
|---|---|---|
| E(S_3) | max 22,774,124 | ≤ 26,340,418 |
| mean E(S_4) | max 23,569,594 | ≤ 29,430,734 |
| mean E(S_5) | max 44,721,905 | ≤ 56,354,242 |
| mean E(S_T) | max 34,743,832 | ≤ 45,115,836 |
| L4 range | 0 of 241,664 | ≤ 0.000188 |
| L5 cap | 0 | ≤ 0.355 |
| T | 0 | ≤ 0.0162 |
| L0 to L2 | 0 of 59 | ≤ 0.00328, 1.5e-9, 0.00856 |

The measurements are un-offset and at the published caps, so they are only loosely comparable.

**7. Silent reliances. WRONG (W1).** Beyond W1, everything I found is listed in Section 11.

## NOT CHECKED

- H_R (excluded).
- H_F (it is a hypothesis).
- The Q_max value (not located in the archive).
- ρ_2 and ε_enc, which were checked only through the author's script. The ρ_2 script does reproduce the archive's un-offset 0.0047198061.
- The packing weights and the Rice cost against code.
- The soundness of F' and the verifier's acceptance.
