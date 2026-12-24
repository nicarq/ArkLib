# Referee report: the cited constants of completeness-final.md

Goal. Independently rerun or recompute every numeric constant that completeness-final.md takes as cited (referee-final.md G3 and Section 6) and say whether each reproduces. I am a checker. I changed nothing outside `offset/referee-constants/` and this file.

## Possible errors in the paper or earlier notes

**None that changes B or ε.** Every constant in scope reproduces. The points below are wording or scope notes, not errors.

1. **π_5 ≤ 0.022587 is a C\* figure.** hr.md computes it at the L4 cap 791,546,721. B is evaluated at C1, where the L4 cap is 776,026,197. V2 correctly uses odd(776,026,197) = 0.003845529, and that value reproduces. A reader who quotes "π_5 ≤ 0.022587" next to B quotes the wrong configuration. The C1 figure is even + odd = 0.021758613.
2. **The excess 0.0009025 in bounds.json uses α rounded down to 0.48027.** The exact certificate α = 0.4802739 gives 0.000902498. Both are below 0.00091, so this is only conservative.
3. **E_plan ≤ 2^16 ("argued") has no derivation I could find.** It is a constant in `soundness-fprime/qmax.py`. It changes H(256) only through 256·2^16 = 2^24, which is negligible. The safe figure is the code bound (2^42.022).
4. **498, 505 and 94 were never regenerated from 999b59f0.** They come from `schedule/referee/proofsize.py`, which rebuilds the grinding plan from the archive schedule file. The C1 planner TSV has no proof-of-work data. The cross-check is that the same reconstruction reproduces the 73,231-byte catalog figure.

## Labels

- **[exact]** exact rational arithmetic, reproduced.
- **[run]** the original script rerun, with output byte-identical to the stored log.
- **[recomputed]** my own independent code.
- **[read]** read only, not run.
- **[not done]**

## Summary table

| # | Constant | Cited value, where | Source | My value | Label | Verdict |
|---|---|---|---|---|---|---|
| 1a | π_3 | 0.119194; final §7, V2 §6, hr Thm 3.6 | hr/annealed.c l3 → l3.log 0.119193, +10^-6 in finish.read_logs | l3.log byte-identical. Independent value 0.119192 | [run] [recomputed] | REPRODUCES |
| 1b | odd K(h), 53 points | hr/l5.log | annealed.c l5 | l5.log byte-identical. Independent values agree at all 11 printed digits | [run] [recomputed] | REPRODUCES |
| 2 | ε(E\*_4) | 0.000157056; V2 §8, v2.log | budget.encoding_bound(True), orbit.md | 0.000157055593 at E = 24,558,998 ≥ E\*_4 | [recomputed] (exact rationals) | REPRODUCES |
| 3 | ρ_2 | 1712285877/(2·10^11) = 0.008561429385; V2 §6, completeness.md Lemma 7.2 | completeness/chain.py rho2, carry/argument.md | 0.008561429384 | [recomputed] (60-digit Decimal) | REPRODUCES |
| 4a | α (d = 128) | 0.48027; proof.md, ledger R4 | certificate.py | 0.480273907, bounds.json byte-identical | [run] | REPRODUCES |
| 4b | annulus excess | 0.00091; orbit.md, budget.LOSS | fourier.py, crosscheck.py, bounds.json | β = 6.772595·10^-6, 64β/α = 0.000902498 ≤ 0.00091 | [run] [exact] | REPRODUCES |
| 4c | pool run-out | ≤ 2^-79; orbit.md g, ledger line 157 | schedule/referee/pool.py | 2^-80.135 (L4), 2^-79.654 (L5), 2^-79.091 (T) | [run] [recomputed] | REPRODUCES |
| 4d | g_8, g_7, g_5 | (1 − 2^-79)(1 − 0.00091)^k | budget.g_rows | 0.992743144648, 0.993647363749, 0.995458273468 | [exact] | REPRODUCES |
| 5a | Rice cost formula | 9 + ⌊u/256⌋ bits, u ≤ 2\|v\|; l5.md Lemma T | golomb_rice.rs at HEAD | matches the code. Payload ≤ 181,151 bits = 22,644 bytes ≤ 24,576 | [read] [exact] | REPRODUCES |
| 5b | once-only PoW sites | 498 per root phase; completeness.md 2.6, ledger P1 | proofsize.py | 505 sites = 498 + 7 fold sites, largest target 12 bits. Byte-total check MATCH 73,231 | [run] | REPRODUCES |
| 5c | tensor count | 22+20+18+17+17 = 94; ledger row Z | proofsize.py | the same list | [run] | REPRODUCES (enters δ only) |
| 5d | E_plan | ≤ 2^16 argued, < 2^32 code | qmax.py constant, K2 | no derivation of 2^16 found | [read] | NOT CHECKED (argued figure); code bound read by referee-final |
| 6a | π_5 at C\* | 0.022587; hr.md §4 | annealed.c l5 + finish.py | even 0.017913084, odd(791,546,721) 0.004673050, up6 sum 0.022587 | [run] [recomputed] | REPRODUCES |
| 6b | even, odd(cap_L4) at C1 | 0.017913084, 0.003845529; V2 §8 | as above, v2.py | 0.01791308388, 0.003845529 | [recomputed] | REPRODUCES |
| 6c | retry-chain rows | a_4, p_4, r̄_4, x_5, p_5min, T_5ex, T_5in range state; v2.log | v2.py | v2.log byte-identical after regenerating its hr inputs. Spot values agree to ≤ 2·10^-9 | [run] [exact] | REPRODUCES |
| 7 | honest H_FS | 2^41.614, 2^42.022; V2 §3, qmax.log | soundness-fprime/qmax.py | 2^41.6141, 2^42.0219 | [recomputed] | REPRODUCES, given the inputs in item 7 |
| 8 | ε_int against (188)–(194) | [2^-114.548, 2^-114.307]; soundness-final P17 | soundness-final/final_checks.py part 4 | the term list matches (189) and (194) | [read] | NOT DONE term by term |

**Effect on B and ε.** None. No constant differs.

## Details

### 1. π_3 and the odd K(h) table

**Rerun [run].** `rerun/run.sh` regenerates `params.txt` with `mkparams.py`, recompiles `annealed.c`, and reruns l3, l5, `finish.py` and then `v2.py` on top of them. Every output is byte-identical to the stored copy: params.txt, mkparams.log, l3.log, l5.log, finish.log and v2.log. The hr pipeline takes 72 s, and v2 takes another 72 s.

**Independent recomputation [recomputed].** The files are `pi/gen_inputs.py`, `pi/pi35.c`, `pi/pi5shell.c` and `pi/odd.py`. Each input is written from the notes' statements, not from budget.py.
- **Colex cylinders.** Rebuilt from the definition. They are identical to params.txt, and the weight beyond cylinder 7 is 1.2473·10^-9.
- **Field digit laws.** Counted exactly, by counting balanced digit tuples in the L6 lifted window. The largest absolute difference to params.txt is 5.6·10^-17.
- **Ψ(h) and Bin_k(h).** Recomputed from the formulas of Lemmas 3.4 and 3.5. Ψ agrees to about 10^-15 relative for h ≤ 0.054, which covers the chosen h of 0.043 to 0.048. The original is larger for h ≥ 0.055, by up to 6.9·10^-6 at h = 0.060. That comes from its truncated −log(1 − x) series with a remainder bound, so it errs upward. Bin_k agrees to 6·10^-15.
- **Hand check of Lemma 3.4.** I re-derived three steps. The fixed-index term (e^{256λ} − 1)(1 − kk/a)|fx| is valid for cylinders on both sides of γ/β. Hoeffding, using ξ² = (2a + 1)ξ − a(a + 1) on the two-point law, gives 56γ + 104γ² per cell and γ″ = (γ + 2γ²)/32768. And T = 2·31·30·14,336, with the two elements sharing the L2 signs.
- **L3 row laws.** These come from a characteristic-function dynamic program over the 80 packing units. The unit factors are Re φ, Re φ², |φ|² and Re φ(2ω), tracked by ground hits. An inverse transform gives the law. X + U then comes from direct convolution. All of this is a float check, not a proof.

Result: π_3 = 0.119192 against l3.log's 0.119193. The table row carries 0.119194. The class sums are 0.042247, 0.035580 and 0.041365, against the original 0.042247, 0.035581 and 0.041366. The reference with the top rows set to zero is 0.072368 against 0.072369. Mine is lower by about 10^-6, which is expected because the original rounds upward.

**L5 under the shell.** My characteristic-function method first gave an even per-coefficient probability of 1.283735·10^-8, against the original 1.283717·10^-8. I traced the gap to the round-off floor of the inverse transform. It is about 10^-13 absolute on a tail sum, and mass sums over about 4,000 entries. So I recomputed with a closed-form count law instead. The number of supports with tuple (nS, nA, nB, n2) is C(32, nS)·48!/(nA! nB! n2! (48 − nA − nB − n2)!), out of C(128, 31). Every convolution in that method is nonnegative. With it, even = 1.283716364·10^-8 per coefficient and 0.01791308388 after the union, which matches 0.017913084. The odd reference is 3.098245·10^-29, identical to the original. K(h) agrees at every one of the 53 points to the 11 significant digits I printed.

**Odd cap argument [recomputed], `pi/odd.py`.** At the 160-point grid the odd bound is 0.003845529 at cap 776,026,197 and 0.004673050 at cap 791,546,721. Both are identical to the cited values. A 640-point grid gives 0.003643 and 0.004428, so the cited values are conservative.

**Logic check [read].** The thresholds 496 and 529 match the L3 interval [−528, 495]. The classes are 80, 192 and 240 positions, which is 10, 24 and 30 per digit index d, since 80 and 272 are multiples of 8. Row 11 at e < 80 holds digit e mod 8. Dropping every L2 pass event except the two top elements' legality is a valid upper bound, and the low digits stay unbiased under it. The 12·(later-cylinder mass) charge is valid. The hazard sup ranges are correct.

### 2. Encoding charge ε(E\*_4)

**Recomputed [recomputed], `constants.py` part 2.** I used exact rationals and wrote my own one-row count polynomial [t^31](1 + t(z² + z^-2))^48 (1 + t(z + 1/z))^32 (1 + 2t)^48. From it I built the seven-fold law, the hinge (4 at d = 0, 224λ/(8|d|) for 0 < |d| < 62), the shift average over u ∈ [−32, 31], c, m and the cut loop.

| Quantity | Value |
|---|---|
| H | 2.310314·10^-6 (256H = 0.000591440) |
| Cut | b = 361,267, and c(1 + mb)^217 ≤ H holds |
| E\*_4 (exact, from my digit laws) | 24,558,997.4528 |
| ε at 24,558,998 | 0.000157055593, cited 0.000157056 |

The unshifted orbit.md version also reproduces. 256H = 0.000548083 against orbit.md's "< 0.000548083". ε(25,033,103) = 0.000148352, which matches encoding.log's 148352/10^9.

I re-derived c and m from fullrank/retries.md by hand. These are Maclaurin per row, AM–GM over the 7 rows (exponent 217), the chord c(v) ≤ 1 + v²(C(k) − 1)/k², and α^-7 on the first seven rows only.

### 3. ρ_2

**Recomputed [recomputed], `constants.py` part 1.** I used Decimal at 60 digits and my own colex cylinders. The row moment is max(Σ_cyl w·c^{31−k}(1 + min(1, 56/n)(c − 1))^k, shell). The bound uses the u-average over [−136, 119], 30 rows and 131,072 coordinates.
- At θ = 7/400 and θ′ = 39/2000 the upper tail is 0.008487689 and the lower tail is 0.000073740. The sum is 0.008561429384, and the cited value is 0.008561429385.
- No other θ on a 0.0005 grid is better.
- The archive's no-offset check 0.0047198061 also reproduces.
- The row bound's hypotheses (|s| ≤ 16, ‖s‖² ≤ 14,336) are taken from carry/argument.md [read]. Its inputs are referee-final's G2, which is out of scope here.

### 4. g_k

- **α.** `archive-rerun/run.sh` reran tables.py, moments.py, verify_moments.py, fourier.py, certificate.py and crosscheck.py in archive B, with no writes there. All six outputs are byte-identical to `results/`, and the refs pass sha256 [run]. α = 0.480273907 ≥ 12/25 [exact].
- **β.** β = 6.772595457·10^-6 (fourier.py, primary grid). The second grid, crosscheck.py, gives a smaller excess of 0.000823.
- **Excess.** 128β/(2α) = 0.000902498 ≤ 0.00091 [exact].
- **Pool.** I ported pool_len myself from `akita-challenges/src/sampler/stream.rs` at HEAD, lines 532 to 610, with accept 5999/10000, fail_bits 132/100, scale 224 and failure bits 161 [read]. The pools are 172, 165 and 151. The exact binomial run-out at rate (12/25)·C(128, 31)/2^99 is 2^-80.135, 2^-79.654 and 2^-79.091 [recomputed]. pool.py reruns byte-identical [run].

### 5. Rice formula, 498, 94, E_plan

- **Rice [read].** I read `akita-params/src/golomb_rice.rs` with `git show HEAD:` at 999b59f0. zigzag(n) = (n << 1) ^ (n >> 63) ≤ 2|n|, the quotient is zigzag >> 8, and the bits per coordinate are quotient + 1 + 8. This is l5.md's 9 + ⌊u/256⌋.
- **Rice bound [exact].** 147,456 + ⌊2·128·⌈√S_T⌉/256⌋ = 181,151 bits, which is 22,644 bytes, the planner's figure. l5.md writes 181,150 bits from Σ|z| < 4,312,955. Both are far below 196,608. The bound holds for every S_T ≤ 49,152².
- **498 and 505 [run].** proofsize.py and ledger/verify.py rerun byte-identical. The site table gives 505 sites, of which 7 are fold sites, so 498 are once-only. The largest target is 12 bits, which is what the 2^19 probes per search in item 7 need. The same reconstruction gives the catalog's 73,231 bytes (MATCH).
- **94 [run].** proofsize.log line 85 gives κ + m_max = [22, 20, 18, 17, 17].

### 6. π_5 and the L4 retry chain

π_5 is in Section 1. v2.log is byte-identical when rebuilt from freshly generated hr logs [run].

Spot assembly [exact], `chain_spot.py`. It uses my ε, g_k, even and odd, my exact E\*_4 = 24,558,997.4528 and E\*_5 = 45,049,062.4657, and V2's θ_5 = 0.126110.

| Row | Mine | v2.log |
|---|---|---|
| a_4 | 0.018801710579 | 0.018801711 |
| p_4 | 0.018644654985 | 0.018644655 |
| r̄_4 | 1.397642699843 | 1.397642700 |
| x_5 | 0.127995950570 | 0.127995951 |
| p_5min | 0.001885950570 | 0.001885951 |
| T_5ex | 0.000441711530 | 0.000441711531 |
| T_5in range state | 0.229019268 | 0.229019266 |

The last row differs by 2·10^-9. That comes from my rounded-up even and odd inputs. The other rows (T_4in, exhaustion) were recomputed by referee-v2-a, so I skipped them.

### 7. Honest H_FS counts

Recomputed [recomputed] from the formula 256·(1 + 6·4,096 + 498)·2^19 + 256·1,411,072 + 256·E_plan. It gives 2^41.6141 with E_plan = 2^16 and 2^42.0219 with E_plan = 2^32. The inputs are:
- 2^19 = 2^(12+7) probes per search, valid because the largest target is 12 bits [run].
- 1,411,072 challenge-group queries per phase. This uses the multiplicity "coordinates + 1" from qmax.py's docstring [read], and its share is 2^28.4, which is negligible.
- E_plan, item 5d.

### 8. ε_int

**[not done]** term by term. final_checks.py part 4 computes a bracket, not a value. It uses ranges for μ′_h ([μ − 2, μ]), β_h, ⌈log n_h⌉ (cap 32) and the range-tree shapes, plus log|C^acc| ∈ [128, 128.563] at L4 and L5. A term-by-term check needs the scheduled μ′_h, n_h, range-tree degrees and frontiers, and N_pair per level from 999b59f0. Getting those is more than an hour.

What I did [read]. `level_numerator` has the same terms, in the same order, as (189): k_ring, ⌈log n⌉, μ′, βμ′, Σμ′(d + 1), Σ(m − 1), 1, β, N^norm and 3μ′. It adds (188)'s fold terms, (191) and (192) under caps, and ε_term. The dominant terms are k_ring = 4,096 at L0 and L1 over |E|, and 1024/|C^acc| at L0. Together they give the order 2^-114.4. ε_int is a soundness quantity and enters neither B nor the completeness ε.

## Not checked

- **ε_int term by term (item 8).** The reason is above.
- **E_plan ≤ 2^16.** No derivation exists to check. The code bound < 2^32 covers it.
- **498, 505 and 94 regenerated from the 999b59f0 planner.** The C1 TSV has no grinding data, and I did not run Rust in /tmp/akita-w2, so I did not modify it.
- **The coefficient-route SIS bits from the planner.** They are on the G3 list but outside this brief.
- **ρ_0, ρ_1 and the inputs of the L2 row bound.** That is referee-final G2. Its arithmetic was already reproduced by referee-final.
- **The hypotheses behind the constants.** Premise L, the colex law with fair signs (range.md H1, H2) and isotropy on I are used as stated. I re-derived only the formulas of Ψ and of the encoding charge.
- **My recomputations of π_3, π_5 and K are double-precision checks without directed rounding.** They confirm the values but are not proofs. The rigorous figures remain the original upward-rounded runs, which reproduce byte for byte.

## Files

Paths are under `offset/referee-constants/`.

| Path | Content |
|---|---|
| `rerun/run.sh`, `run.log` | Regenerates the hr pipeline and v2.log from copies of the original scripts. Every output is IDENTICAL. |
| `archive-rerun/run.sh`, `run.log`, outputs | Archive B covariance and annulus scripts (all IDENTICAL). Also proofsize.log, pool.log and ledger-verify.log (IDENTICAL). |
| `pi/gen_inputs.py`, `compare.txt`, `inputs.txt` | Independent cylinders, digit laws, Ψ and Bin, compared with params.txt. |
| `pi/pi35.c`, `pi35.log` | Independent π_3 by characteristic function and convolution. Its L5 part is superseded by pi5shell. |
| `pi/pi5shell.c`, `pi5shell.log`, `odd.py`, `odd.log` | L5 even and K(h) by the closed-form count law, and the odd cap argument. |
| `constants.py`, `constants.log` | ρ_2, ε(E\*_4), α and excess, pools, g_k, Rice, H_FS. |
| `chain_spot.py`, `chain_spot.log` | V2 chain rows from the recomputed inputs. |

Reproduce:
```
rerun/run.sh > rerun/run.log
archive-rerun/run.sh > archive-rerun/run.log
cd pi && python3 -I gen_inputs.py && cc -O2 -o pi35 pi35.c -lm -lpthread && ./pi35 inputs.txt > pi35.log
cc -O2 -o pi5shell pi5shell.c -lm -lpthread && ./pi5shell inputs.txt > pi5shell.log && python3 -I odd.py > odd.log
cd .. && python3 -I constants.py > constants.log && python3 -I chain_spot.py > chain_spot.log
```
