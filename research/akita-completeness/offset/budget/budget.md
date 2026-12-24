# Public-offset budget, fp32 direct, 30 variables

**Verdict: does not close at the published caps and intervals.** The energy chain closes (c0 = 0.0217 per stage). The L3 range union bound is 2.02, and the L5 range charge of 0.29 exceeds the L5 energy margin. Closing needs the L3 top digit widened to [-17,17] plus either the L5 cap ×2 (0 bytes) or the L5 interval widened by 256 per side. The w2 tooling has no knob to price either interval change.

Archive B: `work/akita-l3-column-marginal/research/akita-completeness`. w2: `/tmp/akita-w2`. Labels: **E** exact (`budget.log`), **P** proved or read in archive, **M** measured, **A** assumed, **D** float diagnostic.

## Layout (P)

| Input | Segment | Ring elts | Base × digits | Law | Fixed |
|---|---|---:|---|---|---|
| S_3, 12×512 | L2 response | 3,072 | 16×3 | (a), depth 3 | per L2 attempt |
| | partials + images | 2,640 | 16×8 | (b) | before L2 search |
| | bits, padding | 192, 240 | {0,1} | none | before L2 search |
| S_4, 8×256 | L3 response U, H | 512, 512 | 32×2 | (a) | per L3 attempt |
| | P (12 openings), T3 (96 images) | 84, 672 | 32×7 | (b) | before L3 search |
| | binary, padding | 192, 76 | | none | |
| S_5, 7×128 | L4 response low, top | 256, 256 | 64×2 | (a) | per L4 attempt |
| | P (8), T (56) | 48, 336 | 64×6 | (b) | before L4 search |
| S_T, 5×128 | L5 response low, top | 128, 128 | 64×2 | (a) | per L5 attempt |
| | P (7), T (56), padding | 42, 336, 6 | 64×6 | (b) | before L5 search |

Sources: reconcile.md:49-81, l4.md:21-30, l5.md:34-41 and 62-68, and referee.md:23-24. Each polynomial packs 32 singles and 48 pairs, so Σw = 224 and Σw² = 416 (field_reduction.rs:362-455, orbit.md:5).

## Means (E; caps at reconcile.md:118-120)

| Input | Rigorous μ | Real prover (M, referee.md:109-120) | Gap | Planner (response_model.rs:22-45) |
|---|---:|---:|---:|---:|
| S_4 | 23,533,051 | 23,484,000 ± 55,900 | +0.21% | 23,696,384 |
| S_5 | 44,476,455 | 44,380,400 ± 137,500 | +0.22% | 44,498,944 |
| S_T | 34,627,629 | 34,489,200 ± 135,100 | +0.40% | 34,668,544 |

Every gap is under 2%. The excess comes from the top-digit bound 2·cap/b² + Σw/4 and the Markov bound on the S_4 H plane (1.24M). Low digits equal (b²+2)/12, and field digits match digitmean.log:1-2. Headroom cap/31 − μ: 5.99% (L4), 5.39% (L5), 5.45% (T).

## c0 per stage (E; balanced, 4,096 tries)

| Scenario | Bytes | c0 | (1−c0)^4096 | (1−c0)^65536 |
|---|---|---:|---:|---:|
| Energy only, published | 0 | 0.0217 | 2^-128.2 | 2^-2,051 |
| Energy, all caps ×1.05 | L4 rank change (fixed_caps.tsv:6) | 0.0665 | 2^-393 | 2^-6,287 |
| Energy, ×1.10 | +206 (capmul_all_1.1.tsv:2) | 0.1072 | 2^-634 | 2^-10,136 |
| Energy, ×1.25 | +1,385, replans L3 (capmul_all_1.25.tsv:2) | 0.2097 | 2^-1,239 | 2^-19,826 |
| Plus range, published intervals | 0 | L5 at −0.26 | fails | fails |
| A: L3 [-17,17], L5 +256 per side | not priced | 0.0155 | 2^-91.4 | |
| A at ×1.10 | +206 + not priced | 0.0994 | 2^-587 | |
| B: L3 [-17,17], L5 cap ×2 | 0 (fixed_caps.tsv:23) + not priced | 0.0270 | 2^-159.8 | |
| B, R3 ×1.07 and R5 ×1.11 | | 0.0260 | 2^-153.6 | |

Published-cap thresholds: E*_4 = 23,852,165, E*_5 = 45,416,063, E*_T = 35,826,171. Range charges at the mean configuration:

- R3 ≤ 0.2006 at [-17,17] and ≤ 0.0445 at [-18,18].
- R5 ≤ 0.2929 at the published interval and ≤ 0.0039 when widened.

With the offset, ε_L4 is 160,088 ppb (1,967,392 ppb for digits in [-17,17]). At a fixed rank, L4 ×1.02 and L5 up to ×3 are free (fixed_caps.tsv:5, 24), and T ×1.05, ×1.1 and ×1.25 cost +104, +206 and +497 bytes (fixed_caps.tsv:30-33).

**L3 tail.** Chord-Chernoff over 30 colex cylinders, union over 65,536 coefficients, gives 2.02 at the published interval [-529,496], so one attempt is not bounded away from 0. The Gaussian proxy gives 0.95 expected exceedances (D), so the true pass rate may be near e^-0.95.

## Assumptions, by load

1. **Full offset independence (A).** Pairwise independence fixes the means but not the per-position energies the range tests need. A Chebyshev union needs +186% to +589% headroom, Bernstein +11.5% to +14.1% (§8). Offsets, including the (b) segments, must come from each attempt's nonce, independent of the masks.
2. **Range charges in a favourable configuration (A, D).** R3 and R5 use mean energies with the L2 and L4 top-digit planes at 0, so they are not bounds for every admitted input. Under full independence their expectation is 1.06 to 1.18 times the mean-configuration value (§7c). R5 rests on α = 12/25 and α^-7 = 170 (orbit.md:12-16). The measured kept fraction 0.792 would give 0.008.
3. **L2 inputs (A).** E_3 ≤ 22,750,000 rests on an unanalysed L2 look-ahead (measured at l4.md:129-137). A uniform L2 middle digit needs a two-level offset. The H plane has only a Markov bound because L3 has no ℓ2 cap. The orbit.md count for 5 and 7 rows was not rerun (ledger.md:39).
