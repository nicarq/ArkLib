Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS — no break found. No input pushed any stage above its proved bound, and the worst whole-chain failure found is 0.0892 against B ≤ 0.4515.

**Issues I can prove:** none. No possible error found in the paper, the two proofs or earlier notes.

**report.md was not written.** The harness refused the Write of `offset/swarm/s18-redteam-completeness/report.md`, and I did not work around the refusal. The full report text is below for you to save; code, run scripts and all logs are in that folder (`logs/analyze.log` is the full comparison).

**Tightest bound:** π_3 (L3 range). Measured 0.0904 against 0.1192, so 24% room. Every other term of B has room of a factor 16 or more.

**Not checked:**
- L0 and L1 at full size and the links L0 → S_1 → L1 → S_2. L0 and L1 are exact one-coordinate laws for the extreme input; S_2 is taken as any legal array.
- Tails below about 10^-6: T_4ex, T_Tin, T_Tex, δ.
- The pool terms g_k and the certified band (the filter is a double-precision predicate that never fails).
- A fixed hostile S_5, and the state event π_5(S_5) > θ_5 other than through its mean.
- The SHAKE256 derivation, capped sampler and digest collisions (offsets are ideal uniform values).
- The verifier, proof of work and codec failures.

---

# s18 red team: honest-prover failure rates of F′ at C1 against the proved bounds

Base commit efbd142fd, branch akita-offset-completeness. Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719 (read only, nothing built from it). 24 December 2026.

Labels: [exact] exact or upward-rounded computation of a law for a stated input; [run] Monte Carlo output; [read]; [argued]; [guess].

A simulation cannot confirm a bound. It can only fail to refute it on the inputs tried and above its resolution.

## 1. What was built

All in `offset/swarm/s18-redteam-completeness/`.

| File | Content |
|---|---|
| `chain.c` | Simulator of one candidate chain of F′ at C1, stages L2 to T at full size; own chain logic, from completeness-final.md 2.3–2.5 and premise L |
| `s45.c` | Stage adversary: fixed hostile legal S_4, first admitted of 4,096 L4 attempts, then one L5 attempt |
| `hc2.c` | Hill-climbing adversary over S_2 whose objective is the proof's formula for the L3 top rows (hr.md Lemma 3.4, determinant form) |
| `l2exact.c` | Exact expected out-of-range coordinates at L2 for a position-constant S_2 (row-law recursion and cylinders of `range/exact.c`) |
| `l01_exact.py` | Exact one-coordinate tails at L0 and L1 for the extreme-magnitude input (big integers) |
| `analyze.py`, `run_l3_screen.sh`, `run_final.sh`, `run_s45.sh`, `logs/`, `work/` | Intervals, runs with seeds, outputs, inputs |

**Simulator** [read, then run].
- **Shapes.** L2 30×1024, L3 12×512, L4 8×256, L5 7×128, T 5×128, ring dimension 128.
- **Fold.** z[p] = Σ_r c_r·Pack(S[r·P+p]) in Z[X]/(X^128+1). `chain pi` confirms PᵀP = diag(w) and A_j = 392 for all 128 shifts.
- **Masks.** L2, L3: colex unranking of a uniform 98-bit rank with fair signs; inclusion frequencies match the exact cylinder values (max |z| 3.08 over 128 indices, n = 4,000,000). L4, L5, T: uniform signed 31-subset accepted when max |ĉ| ≤ 13 on the odd 256th roots; acceptance 0.792.
- **Offsets.** Independent uniform: [−136,119] at L2, [−16,15] at L3, [−32,31] at L4 and L5, fresh per attempt; none at T.
- **Tests.** [−2184,1911], [−528,495], [−2080,2015] on y = z + o; caps 776,026,197, 1,603,011,704, 1,135,350,370; T also tests |z| < 2^15 and Σ(9 + ⌊2|v|/256⌋) ≤ 196,608 bits.
- **Witnesses.** Cell kinds of L7–L10; field cells are balanced digits of a uniform element of the lift window; binary cells uniform on {−1,0}; the field cells of S_5 and S_T are drawn once, before the attempts.
- **Retries.** One attempt at L2 and L3; first admitted of 4,096 at L4, L5, T (chain_n of completeness-v2.md Section 4).
- **One sample** is one candidate chain from a fixed S_2 with all randomness fresh. Per-attempt rates use the first two attempts of each retry stage.

**Validation** [exact, run; `logs/validate_l3.log`]. On two S_3 arrays sampled from the all −8 input, `range/exact.c` gives 0.079555 and 0.080505 expected out-of-range L3 coordinates. The simulator gives 0.079695 and 0.080745 on the same arrays (600,000 attempts each, standard error 0.00037). Energy means of S_4, S_5, S_T (23.49–23.51M, 44.40M, 34.50M) match referee-v2-b.

**L0 and L1 are not simulated at full size.** One L0 sample costs about 2·10^11 additions and the rate to resolve is 2·10^-4. They are evaluated by exact one-coordinate laws. S_2 is any legal array, which is what the proof quantifies over.

## 2. Search for worst inputs

Under F′ the adversary reaches L3 to T only through the top digits of y_2, that is through the law of z_2.

1. **Hill climb on the proof's formula** [run, `logs/hc_*.log`]. Coordinate ascent over the 128 digits of one cell, from three starts (all −8, uniform random, random ±). All three end at the all −8 cell, log J = 0.1974.
2. **Screen of 15 structured inputs at L3** [run, `logs/l3_*.log`]: 200,000 chains for position-constant inputs, 40,000 for the others.
3. **Full chains** on 11 synthetic inputs and 6 real dumps [run, `logs/chain_*.log`].

| Input | Kind | E z_2² (mean) | L3 expected bad coordinates (screen) |
|---|---|---:|---:|
| `zero` | constant | 0 | 0.0722 |
| `w1only` | −8 where w = 1 (aligned with the 392 overlap) | 14,884 | 0.0773 |
| `const:-4` | constant | 26,058 | 0.0784 |
| `uniform` | random | 34,972 | 0.0813 |
| `lat16` | packed values in 16Z (lattice) | 44,769 | 0.0817 |
| `mult_half` | digits in {−8,0} (lattice) | 52,108 | 0.0802 |
| `rows:15` | half the rows −8 (sparse) | 52,265 | 0.0814 |
| `const:7` | constant | 79,951 | 0.0882 |
| `w2only` | −8 where w = 2 | 89,135 | 0.0892 |
| `alt` | −8, 7 alternating | 90,385 | 0.0877 |
| `posrand` | one random ± cell everywhere | 91,561 | 0.0874 |
| `pm` | random ± per digit | 91,945 | 0.0880 |
| `posvar8` | −8 with 1/16 of digits 7, positions differ | 102,745 | 0.0884 |
| `const:-8` | extreme magnitude, constant | 104,291 | 0.0901 |

The rate rises with the energy of z_2 and nothing else moved it. All −8 maximises E z_{2,i}² (105,744.5 at coordinate 90 [exact], the proof's 105,744.44) and is the hill climb's fixed point.

## 3. Per stage: largest rate found against the proved bound

Intervals: Wilson 95% for a proportion, 1 − 0.05^{1/n} for a zero count, ±1.96 standard errors for a mean.

| Term of B | Proved | Largest found | Input, sample | Found / proved |
|---|---:|---|---|---:|
| ρ_0 | 0.003279283 | 1.976·10^-4, union over 5,242,880 coordinates [exact] | every digit of magnitude 64 | 0.060 |
| ρ_1 | 1.479·10^-9 | 7.34·10^-11, union over 524,288 coordinates [exact] | every digit of magnitude 4 | 0.050 |
| ρ_2, expected count | 0.008561429 | 3.758·10^-4 [exact] | all −8 | 0.044 |
| ρ_2, any coordinate | 0.008561429 | 1.0·10^-4 [2.7·10^-5, 3.6·10^-4] [run] | `pm`, 2 of 20,000 | 0.012 (upper 0.043) |
| π_3, expected count | 0.119194 | 0.09043 ± 0.00059 [run] | all −8, 1,000,000 chains | **0.759** (upper 0.764) |
| π_3, any coordinate | 0.119194 | 0.08590 [0.08535, 0.08645] [run] | all −8, 1,000,000 chains | 0.721 |
| T_4in | 0.089525 | 0 of 914,102 (upper 3.3·10^-6); max E(S_4) 24,005,318 against 24,558,997.5; gap 17.6 sd | all −8 | < 4·10^-5 |
| T_4ex | 10^-12 | 0 of 914,102; one attempt used | all −8 | not resolved |
| T_5in energy | 0.001466622 | 7.7·10^-6 [3.7·10^-6, 1.6·10^-5], 7 of 914,102 | all −8 | 0.005 (upper 0.011) |
| T_5in range state | 0.229019 | ≤ 9.4·10^-4, Markov on the measured mean L5 range rate | all −8 | < 0.005 |
| T_5ex | 0.000441712 | 0 of 914,102; at most 2 attempts used | all −8 | not resolved |
| T_Tin | 10^-12 | 0 of 914,102; max 35,119,447 against 36,098,785; gap 12.2 sd | all −8 | not resolved |
| T_Tex | 10^-12 | 0 of 914,102; at most 2 attempts used | all −8 | not resolved |
| **B** | **0.451488** | **0.0892** = 0.08590 simulated L2–T + 0.00328 (ρ_0 + ρ_1 as proved); upper 0.0897 | all −8, 1,000,000 chains | **0.198** |

- **π_3 on other inputs.** `posvar8` gives 0.0910 ± 0.0019 (100,000 chains) and `pm` 0.0896 ± 0.0042 (20,000). Both are indistinguishable from all −8; the largest upper limit is 0.0937, which is 0.786 of the bound.
- **Whole chain on other inputs** [run]. `pm` 0.0890 (upper 0.0930), `alt` 0.0878, `w2only` 0.0871, `const:7` 0.0853, six dumps 0.074–0.083, `zero` 0.0737. With exact L0 and L1 values instead of the proved ρ_0, ρ_1 the worst is 0.0861.

**One-attempt claims inside the terms** [run unless marked].

| Claim | Proved | Found |
|---|---:|---|
| L4 attempt admitted on a good S_4 | ≥ 0.018645 | 1,828,202 of 1,828,204 on reached S_4; 0.6378–0.6457 on hostile legal S_4 with E ≤ E\*_4 (four kinds, 3,200,000 attempts) |
| L4 range failure, any legal S_4 with E ≤ E\*_4 | ≤ 1.571·10^-4 | 0 of 1,828,204 reached; 0 of 3,200,000 hostile; 1.83·10^-7 expected bad coordinates under the unfiltered shell for the position-concentrated S_4 [exact] |
| E‖z‖² = 31·E(S) under the filter | identity | 0.99900–1.0016 on hostile S_4; 0.99999 on reached S_4 |
| One L4 attempt has E(S_5) > E\*_5 | ≤ 1.049·10^-3 | 13 of 1,828,204 = 7.1·10^-6 |
| Selected S_5 from hostile S_4 has E(S_5) > E\*_5 | ≤ 1.467·10^-3 | 0 of 1,200,000 (three kinds) |
| L5 even-position range failure | ≤ 0.025036 (r̄_4·even) | 1.03·10^-4 on reached S_5; 1.05·10^-4 from hostile S_4 |
| L5 odd-position range failure | ≤ 0.003846 | 0 of 1,828,204; 0 of 1,200,000 from hostile S_4, including the kind that loads all four top cells under 16 odd positions |
| T attempt accepted, any legal S_T with E ≤ x_T | ≥ 0.014281 | 1,828,203 of 1,828,204 reached; 0.6359–0.9911 on hostile S_T (four kinds, 400,000 attempts each) |
| T payload ≤ 196,608 bits when the cap passes | deterministic | 9·16,384 + √(16,384·cap_T)/128 < 181,153 [exact]; largest payload seen on reached S_T 166,302 bits |

## 4. Which bound is tightest

1. **π_3 is the only term of B within a factor 2 of its measured value.** Even the zero input gives 0.0722. The input moves the rate by a factor 1.25 at most; the proof allows 1.65 (hr.md Section 3, 0.0724 to 0.1192).
2. **Why the rest of that room looks unreachable** [argued]. Lemma 3.4's worst case is a z_2 pair whose variance sits in one direction. A real cell's negacyclic shifts span at least two dimensions, and the all −8 cell is already concentrated at the lowest frequencies (about 82% of its energy there [guess, not computed]). The hill climb finds nothing above it.
3. **Attained intermediate quantities.** E z_{2,i}² ≤ 105,744.44 is attained by all −8 [exact]. These are means inside T_4in, whose tail is 17.6 standard deviations away.
4. **Everything else has room of a factor 16 or more**: ρ_0 16.6, ρ_1 20.2, ρ_2 22.8, the retry terms far more.

A change that tightens the L3 interval, widens the L2 top digit or drops the L3 offset would hit π_3 first.

## 5. Observations

- **ρ_0 exponent.** `carry/argument.md` uses the first excluded integers 112,348 and 149,797. With the interval ends the same formula gives 3.2805·10^-3, above the cited 3.2793·10^-3. The cited value is the right one [exact, `logs/l01_exact.log`]. Not an error.
- **Correlation helps the prover at L2.** All −8 has expected count 3.76·10^-4 [exact] but 0 failures in 1,000,000 chains, because its 1,024 positions carry the same z_2. Decorrelating costs energy (`pm`: about 1·10^-4).
- **Quenched below annealed at L3 for all −8.** 0.0796 and 0.0805 on two sampled S_3 against the mean 0.0904; the mean is carried by draws with large top digits.
- **Hostile S_4 and S_T sit at admission 0.64**, which is P(Exp(1) ≤ cap/31E) for a single-frequency array. Nothing tried came within a factor 30 of the Markov floors 0.0186 and 0.0143.
- **Retries never went past the second attempt** in 914,102 completed chains.

## 6. Proposed text changes

None to the two proof documents. Optional sentence for completeness-final.md Section 9, "Verified by independent referees":

> swarm s18. An independent simulator of chain_n at C1 with a hill-climbing adversary over S_2 found no rate above its bound. Worst input all −8: L3 0.0904 expected bad coordinates against π_3 ≤ 0.1192 (1,000,000 chains), chain failure 0.0892 against B ≤ 0.4515. L0, L1 and L2 extreme inputs by exact law: 6%, 5% and 4% of ρ_0, ρ_1, ρ_2. This is sampled and proves nothing.

## 7. Not checked

- **L0 and L1 at full size, and the links L0 → S_1 → L1 → S_2.** No joint L0 or L1 response was simulated; S_2 is an arbitrary legal array, not a reachable one.
- **Exact-law maxima are for stated inputs.** The extreme inputs maximise every coordinate's variance; I did not prove they maximise the tail.
- **Tails below about 10^-6**: T_4ex, T_Tin, T_Tex, δ, and T_4in beyond "0 of 914,102".
- **The pool and certified band.** g_8, g_7, g_5 and the I-versus-A sandwich are not exercised.
- **A fixed hostile S_5** (p ≥ p_5min on 𝒮_5). Hostile S_4 and S_T were run.
- **The state event π_5(S_5) > θ_5** is bounded only through the mean L5 range rate.
- **Ideal offsets** (model M\*). SHAKE256 derivation, capped sampler and digest collisions are not simulated. Binary cells are i.i.d. uniform; the exact law differs by at most 99/2^32 per element.
- **Acceptance, proof of work, codec failures.**

## 8. Commands and exit codes

Run from `offset/swarm/s18-redteam-completeness/`. Thread t of a run with seed s uses xoshiro256\*\* seeded from s·1,000,003 + t; synthetic random inputs use seed 1.

```
cc -O3 -march=native -o chain chain.c -lpthread -lm            # exit 0 (one unused-variable warning)
cc -O3 -march=native -o s45 s45.c -lpthread -lm                # exit 0
cc -O3 -march=native -o hc2 hc2.c -lm                          # exit 0
cc -O2 -ffp-model=strict -o l2exact l2exact.c -lm              # exit 0
cc -O2 -ffp-model=strict -o work/exact ../../range/exact.c -lpthread -lm   # exit 0
python3 -I ../../range/params.py work/params                   # exit 0; params_l3.txt identical to /tmp/range_run's
./chain pi                                                     # exit 0
./hc2 m8 1 12 logs/hc_m8.bin; ./hc2 rand 5 30 logs/hc_rand5.bin; ./hc2 pm 9 30 logs/hc_pm9.bin   # exit 0 each
python3 -I l01_exact.py > logs/l01_exact.log                   # exit 0
./l2exact work/params/params_l3.txt work/cell_{m8,alt,p7}.bin  # exit 0 each
./run_l3_screen.sh                                             # 15 runs, seeds 101-115, exit 0 each (logs/run_l3_screen.out)
./chain dump3 const:-8 {11,12} work/s3_m8_N.bin 1; ./work/exact l3 work/params/params_l3.txt work/s3_m8_N.bin; ./chain q3 work/s3_m8_N.bin 600000 {511,512} 12   # exit 0 each
./chain dump4 {pos:64,posd:64} 0 work/s4_*.bin 1; ./work/exact l5 work/params/params_l5.txt work/s4_*.bin 1 1   # exit 0 each
./run_final.sh                                                 # 25 runs, seeds 1001-1114, exit 0 each (logs/run_final.out)
./run_s45.sh                                                   # 3 runs, seeds 1201-1203, exit 0 each (logs/run_s45.out)
python3 -I analyze.py logs > logs/analyze.log                  # exit 0
```

- `work/exact_e` was `range/exact.c` with `%.6f` replaced by `%.6e`, used only to print the 1.83·10^-7 value.
- The screen runs used `chain.c` before the `dump4` mode was added; no other line changed.
- Binaries were removed after the runs.
- The dumps are `/tmp/akita-w6/runs/dump_*/dump/l3908608.i8` (un-offset prover, used only as S_2 inputs).

**Sample counts.** 1,000,000 chains for all −8; 200,000 each for `zero`, `alt`, `const:7`, `w2only`; 100,000 for `posvar8` (L2 and L3 only); 20,000 each for `pm`, `uniform`, `lat16`, `mult_half`, `sparse`; 10,000 for each of six dumps; 3,200,000 L4 attempts and 1,600,000 T attempts on hostile states; 1,200,000 selections from hostile S_4.
