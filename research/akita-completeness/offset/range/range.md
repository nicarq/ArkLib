# Coefficient ranges at L3 and L5

Goal: the honest Akita prover finishes with high probability for every admitted input at the fp32 direct 30-variable schedule, with at most 5KB of extra proof.

Labels: exact (rational or upward-rounded floats), archive, argued, measured, guess.

## Verdict

Both gaps close at 0 bytes if two measured pass rates hold. The prover computes F, the exact expected count of out-of-range coefficients in its next stage, and continues below a threshold. With the free cap factors L4 ×1.02 and L5 ×1.1, every stage has c0 = 0.0344 and fails 4,096 tries with probability at most 2^-203.3 (exact).

## Still open

1. **Published caps fail.** At design charges, c0 = −0.0032 (exact, `chain_cases.log`). 65,536 tries (about 7 bytes, the brief's price) close only if the prover tests z+u unshrunk (c0 = 0.0045).
2. **Pass rates are measured.** All 8 sampled inputs pass (F3 ≤ 0.1517, F5 ≤ 0.0302; `exact.log`). Rigor needs Pr[F3(S_3) > 0.16] within L2's margin (L2 has no chain, `../README.md:77`) and Pr[F5(S_5) > 0.035] ≤ 0.01.
3. **α is not improved.** `alpha.py` reproduces the certificate's moments and α ≥ 0.48027 exactly. A degree-60 polynomial search did not beat it. It is not needed.
4. **The cheap bound is too loose.** Bentkus–Dzindzalieta (`tail.c`) gives F3 ≤ 0.655 and F5 ≤ 0.224, 4.3× and 7.4× exact (`bd.log`). No free cap closes with it.
5. **Prover cost.** The L3 test takes 459 CPU-seconds per L2 candidate, and the L5 test 2.3 (measured).

## Method (`exact.c`)

Given the supports, a coefficient is a sum of independent ±|cell| terms (H1). A row's law is e_k of two-point laws per colex cylinder over C(a, k). Rows convolve. All terms are nonnegative and rounded up. Cylinders past 7 add 1.5·10^-8 at L3. At L5 the shell law is shift-invariant, and each nonzero row costs 25/12 (H3). Pr[some exceedance] ≤ F.

## Gap 1 (L3)

[−528, 495] equals the budget's interval: 496 and 529 are the first excluded integers. The design shrinks it by the offset range to [−512, 480] (`../README.md:23,65`).

| F3, 8 inputs | shrink (design) | z+u tested | no offset |
|---|---:|---:|---:|
| exact | 0.1450–0.1517 | 0.0762–0.0800 | 0.0705–0.0741 |
| input 0, measured (exact) | 0.1509 (0.1507) | 0.0799 (0.0794) | 0.0737 (0.0736) |

When F3 ≤ 0.16, one attempt passes the range test with probability at least 0.84 (exact under H1, H2, H4). The budget's Gaussian proxy (0.95) omits the 1/(y√2π) factor.

## Gap 2 (L5)

[−2080, 2015] shrinks to [−2048, 1984], and F5 is 0.0286–0.0302 (exact under H1, H3, H4). Testing z+u gives 0.0178–0.0189. On input 0 the unfiltered shell gives 1.10·10^-4 exact and 1.19·10^-4 measured (`mc.log`). The filtered law measures 1.08·10^-4, so the remaining slack is mostly (25/12)^7. The budget's 0.29 was a Chernoff shell tail, 1.6·10^-3, times 170 (`../budget/budget.log:116`).

Orbit symmetry fails: aligned challenges in the inner set make orbit averages depend on c (argued). Counting only nonzero rows gains nothing, since all seven are nonzero everywhere (exact).

## Chain (`chain.py`: budget.py plus r3 = 0.16, r4 = 0.01, r5 = 0.035)

Every row costs 0 bytes (`../pricing/fixed_caps.tsv`).

| caps | c0 | 4,096 tries |
|---|---:|---:|
| published | −0.0032 | fails |
| L5 ×1.05 | 0.0182 | 2^-107.3 |
| L5 ×1.1 (line 19) | 0.0233 | 2^-137.6 |
| L4 ×1.02, L5 ×1.1 (lines 5, 19) | 0.0344 | 2^-203.3 |
| L5 ×2 (bits 195.8 → 184.2) | 0.0251 | 2^-148.1 |

Testing z+u (r3 = 0.09, r5 = 0.025) gives 0.0368 on the fourth row.

## Hypotheses

- H1: signs are uniform and independent of the rank (`../../refs/stream.rs:10-13`; archive).
- H2: L3 masks follow the colex law of the first 2^98 ranks (`../budget/budget.log` §2; exact).
- H3: L5 rows are independent and uniform on an accepted set with inner shell mass ≥ 12/25 (`../../admissionlaw/orbit.md:12`; archive).
- H4: offsets are fresh per attempt and independent of masks and cells (design).
- H5: the look-ahead requires F3 ≤ 0.16 at L2 and F5 ≤ 0.035 at L4. The verifier is unchanged (`../README.md:26`).
- H6: budget.py's energy inputs. Range and energy failures combine by a union bound.

`sh run.sh` reproduces every log from inputs sampled by `gen_inputs.py`.
