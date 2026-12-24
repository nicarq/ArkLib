Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

Three printed figures are rounded to nearest and fail as upper bounds; one label in hr.md is wrong. None changes a theorem. All twelve cited rows of B are certified upper bounds, and ε(0) < 2^-162.05 is certified.

`report.md` was NOT written: the harness refused the write of a report file. The full report is this message; please save it as `offset/swarm/s19-rigorous-numerics/report.md` if you need it on disk. Everything else is in that directory.

## Possible errors in the proofs or earlier notes
1. **"B^256 ≤ 2^-293.694" does not follow from B ≤ 0.451487605665.** [exact] 256·log2(0.451487605665) ∈ [−293.693878225, −293.693878224], so the cited B gives only 2^-293.693. `v2.py` prints the float with `:.3f`. Places: completeness-final.md lines 30, 529, 553; completeness-v2.md line 386. It is true for the certified B below (2^-293.6953).
2. **"ε_coll ≤ 2^-205.808" is false.** [exact] log2(50,721,536²/2^257) ∈ [−205.807809801048, −205.807809801047]. The correct figure is 2^-205.807. Places: completeness-final.md lines 34, 116, 136, 557; fixes-final/CHANGES.md line 66.
3. **"ε(0) = 2^-162.05094" is a rounded value, not a bound.** [exact] log2 ε(0) ∈ [−162.050939338132220, −162.050939338132219]. ε(0) ≤ 2^-162.050939 holds; ≤ 2^-162.05094 fails by 6.6·10^-7 bits. Places: completeness-final.md line 602, referee-fixes.md lines 30 and 91 (stated as equalities).
4. **hr.md line 118 names the wrong h.** [run] L3 picks h = 0.043, 0.046, 0.047 (grid indices 13, 16, 17; Ψ ≤ 1.441, 1.562, 1.611). `l3.log` prints "0.044, 0.047, 0.048" because `printf("%.3f")` rounds up under FE_UPWARD. hr.md copies those labels and quotes Ψ "between 1.48 and 1.67". The computation used the right grid points.

## Method
- `certify.py` [exact]: integers and Fractions only, with its own exp, ln, log2 and 2^x enclosures (rational Taylor series, explicit remainders, outward rounding at 320 bits). It wraps `budget.exp_enc` and checks all 19,774 enclosures the proof scripts compute against the independent one.
- `cert_upward.c` [run]: `hr/annealed.c` with every +, ×, ÷ done as software upward rounding (TwoSum, `fma` error terms, `nextafter`). It never touches the rounding mode.
- `cert_annealed.c` [run]: a second certificate, plain round-to-nearest with a tracked operation depth k and the bound value·(1 + k·2^-51).

## Audit: is each row's arithmetic a proof?
| Row | Program | Verdict |
|---|---|---|
| ρ_0, ρ_1 | `fixes-final/code_facts.py` part 2 | Not a proof as written: 60-digit Decimal `exp()` to nearest. Margin 2.4·10^-8 relative (ρ_0). Recomputed with enclosures: holds |
| ρ_2 | `completeness/chain.py` `rho2` | Proof (Fractions, outward exp). Recomputed with checked exp |
| π_3 | `hr/mkparams.py` → `hr/annealed.c l3` → `finish.read_logs` | Proof only if FE_UPWARD is honoured. Closed by both C reruns |
| T_4in, T_4ex, T_5in energy, T_5ex, T_Tin, T_Tex, δ | `v2.py`, `chain.upper_tail`, `final.py` | Proof (Fractions, `exp_hi`, `sqrt_hi`) |
| T_5in range state | `annealed.c l5` → `finish.make_B`, `odd_worst` → `v2.py` | Same condition as π_3. Closed: `cert_upward.c` reproduces it bit for bit |
| g_k, α, excess, pool | archive `certificate.py`, `fourier.py`, `pool.py` | Integers and Fractions [read]; three final inequalities rechecked |
| ε(E*_4) | `budget.encoding_bound` | Fractions [read]; rerun, not reimplemented |
| ε_pow | `final.py` parts C, G | Analytic inequality; the Decimal step is sound by margin, not by directed rounding. Recomputed |
| ε_samp, ε_coll | `final.py` part F | Exact values; printed through float `log2` (item 2) |

Floating point used as if exact:
1. `hr/annealed.c`: every convolution, tail sum, hazard supremum and the 1/C(128,31) product, relying on `fesetround(FE_UPWARD)` and `-ffp-model=strict`. No truncated convolution: laws keep full support, and later cylinders are charged 12× their weight.
2. π_3 passes through `printf("%.6f")`, then `finish.read_logs` adds 10^-6 (sound).
3. `finish.odd_worst` builds its Z grid with a float power (harmless: any grid is valid).
4. Grid searches over h (31 at L3, 53 at L5) and θ: a minimum of valid bounds, so sound.
5. Float parameter searches in `v2.search`, `chain.terminal_bound`, `budget.best_y`, `budget.optimise`: they choose parameters that are then evaluated exactly.
6. `v2.py` `lg()`: float log2 behind "−293.694", "N = 112" and the superseded "< 2^-121.4454".
7. `final.py` part C: float `log1p` compared with −128.0.
8. `final.py` part G: float sums of `2.0**t`; four PASS checks are float comparisons, the tightest with 9·10^-6 bits of margin (superseded figures).
9. `final.py` part G Decimal: `exp()` and `2 ** -162.05` to nearest, half-even sums, no upward factor on ε_coll.
10. `code_facts.py` `hoeffding_tail`: Decimal exp to nearest.
11. Archive `pool.py`: float `log2` for the 2^-79 claim (0.09 bits of margin).
12. `referee-constants` recomputations, as that report says.
13. Monte Carlo (`sim_h.py`, hr.md line 184) feeds no row [read].
14. Series: `budget.exp_enc` and `mkparams.neg_half_log1m_hi` carry correct remainders [read]. Archive `fourier.cosine_table` was not re-derived.

## Results
- [exact] `mkparams.main()` with checked exponentials reproduces `hr/params.txt` byte for byte. All 4,877 real inputs are hex floats of at most 53 bits.
- [run] `cert_upward.c l5`: all 53 `K` lines and `EVEN` equal `hr/l5.log` bit for bit, so the cited values are upper bounds without trusting the rounding mode.
- [run] `cert_upward.c l3`: π_3 ≤ 0.119192182491432; rounded up to six places it is the logged 0.119193.
- [run] `cert_annealed.c`: π_3 ≤ 0.119192182496, even ≤ 0.017913083877498, K(h) at most 2.0·10^-11 relative above `l5.log`.
- [exact] With the stored logs, `v2.evaluate` reproduces all twelve cited rows digit for digit.

Certified table (C1, parameters of v2.log; rounded up at 10^-12). U = software-upward inputs, N = depth-tracked round-to-nearest inputs.

| Row | Cited | Certified U | Certified N |
|---|---:|---:|---:|
| ρ_0 | 0.003279282600 | 0.003279282523 | 0.003279282523 |
| ρ_1 | 0.000000001500 | 0.000000001479 | 0.000000001479 |
| ρ_2 | 0.008561429385 | 0.008561429385 | 0.008561429385 |
| π_3 | 0.119194000000 | 0.119192182492 | 0.119192182496 |
| T_4in | 0.089525291961 | 0.089525291961 | 0.089525291961 |
| T_4ex | 0.000000000001 | 0.000000000001 | 0.000000000001 |
| T_5in energy | 0.001466622266 | 0.001466622266 | 0.001466622266 |
| T_5in range state | 0.229019266418 | 0.229019266418 | 0.229019266429 |
| T_5ex | 0.000441711531 | 0.000441711531 | 0.000441711531 |
| T_Tin | 0.000000000001 | 0.000000000001 | 0.000000000001 |
| T_Tex | 0.000000000001 | 0.000000000001 | 0.000000000001 |
| δ | 0.000000000001 | 0.000000000001 | 0.000000000001 |
| **B** | **0.451487605665** | **0.451485788059** | **0.451485788074** |

- No cited row fails to be an upper bound.
- One row is weaker under the second certificate only: T_5in range state, +1.1·10^-11. Taking the larger of cited and N in every row gives B ≤ 0.451487605676, below 0.451487606 and below 0.451487613.
- The brief's 0.451487613 is referee-v2-a's own figure; the proof cites 0.451487605665.

B^256 [exact]:
- Certified B: 256·log2 B ∈ [−293.695365082, −293.695365081].
- Cited B: [−293.693878225, −293.693878224].
- Weakest B: [−293.693878216, −293.693878215].
- The smallest N with B^N ≤ 2^-128 is 112 for both certified and cited B.

ε terms [exact]:
- 2^(g+7)·ln(1 − 2^-g) ≤ −128 for every g in 1..57.
- ε_pow = 6,419,200·e^-128 ∈ [1.6511526404866189256448362866301410482582, …583]·10^-49; log2 ∈ [−162.051003153400411, −162.051003153400410]. "≤ 2^-162.051" holds with 3.2·10^-6 bits of room.
- log2 ε_samp = −176.515476456…: "≤ 2^-176.515" holds.
- log2 ε_coll = −205.807809801…: see item 2.
- log2 ε(0) ∈ [−162.050939338132220, −162.050939338132219], the same for certified, cited and weakest B. ε_pow is 99.995576% of it.
- ε(2^32 − 1) < 2^-129 with margin 0.517346193555·2^-161; ε(2^32) > 2^-129.
- The N_d thresholds 2^42.18 and 2^47.52 hold (exact 42.182348 and 47.524600).
- ρ_0 = 0.003279282522559746…, ρ_1 = 0.000000001478524806…, ρ_2 ≤ 0.008561429384352.
- α = 0.4802739… ≥ 12/25; 64β/(12/25) = 0.000903012728 ≤ 0.00091; pool run-out 2^-80.1346, 2^-79.6535, 2^-79.0910, each ≤ 2^-79.

## Proposed text changes
- completeness-final.md lines 30, 529, 553 and completeness-v2.md line 386: "2^-293.694" → "2^-293.693" (or cite π_3 ≤ 0.119192183, giving B ≤ 0.451485789 and 2^-293.695).
- completeness-final.md lines 34, 116, 136, 557 and CHANGES.md line 66: "2^-205.808" → "2^-205.807".
- completeness-final.md line 602: "ε(0) = 2^-162.05094" → "ε(0) ≤ 2^-162.050939".
- hr.md line 118: "0.044 to 0.048, with Ψ between 1.48 and 1.67" → "0.043, 0.046 and 0.047, with Ψ between 1.44 and 1.62".
- `v2.py` and `final.py`: print log2 upper bounds rounded up, not with `:.3f`.

## What the certificates rest on [argued]
- IEEE binary64 round-to-nearest, correct `fma` and `nextafter`, no reassociation (clang `-O2`, `-ffp-contract=off` for `cert_upward.c`).
- Standard theorems: TwoSum is exact; `fma(a,b,-p)` is the exact product error without underflow (2^-960 guard); `fma(q,b,-a)` is the exact quotient residual.
- The depth rule in the header of `cert_annealed.c`.

## Not checked
- The mathematics behind each formula; this slice is arithmetic only.
- Archive `fourier.py` and `certificate.py`: read, not rerun or re-derived.
- `budget.encoding_bound` and `v2.evaluate`: rerun, not reimplemented.
- The other configurations in v2.log and `finish.log` at cap 791,546,721.
- The counts 498, 91,652,480 and 50,721,536 themselves.
- ε_int and all soundness numbers.

## Record
Base commit efbd142fd. Akita revision 999b59f0 (no Akita code built or read). Host arm64, Apple clang 21.0.0, Python 3.15.2, standard library only. Run in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s19-rigorous-numerics/`:

| Command | Exit | Time |
|---|---|---|
| `cc -O2 -Wall -o /tmp/s19_cert_annealed cert_annealed.c -lpthread -lm` | 0 | |
| `/tmp/s19_cert_annealed l5 ../../hr/params.txt > cert_l5.log` | 0 | 4.6 s |
| `/tmp/s19_cert_annealed l3 ../../hr/params.txt > cert_l3.log` | 0 | 2.0 s |
| `cc -O2 -Wall -ffp-contract=off -o /tmp/s19_cert_upward cert_upward.c -lpthread -lm` | 0 | |
| `/tmp/s19_cert_upward l5 ../../hr/params.txt > up_l5.log` | 0 | 7 min 29 s |
| `/tmp/s19_cert_upward l3 ../../hr/params.txt > up_l3.log` | 0 | 32 s |
| `python3 -I certify.py > certify.log` | 0 | 106 s, "all checks passed" |

Files there: `certify.py`, `certify.log`, `cert_upward.c`, `up_l3.log`, `up_l5.log`, `cert_annealed.c`, `cert_l3.log`, `cert_l5.log`. No existing file was edited; nothing was committed.
