# Referee report on completeness-v2.md (referee B: end to end and empirical)

**Verdict.** I found nothing that breaks Theorem 7.9. Every intermediate quantity I could simulate is below its proved bound, most of them by wide margins. Premise L matches the real prover exactly on six dumped transcripts. The policy and hash budget match `soundness-fprime/qmax.log`. `v2.py` reproduces `v2.log` byte for byte, and the final bound recomputes from the per-term values.

**Agreement with a simulation is not a proof.** A Monte Carlo run can refute a bound when a sampled value lands above it beyond sampling error. It cannot confirm a bound: it never sees an input I did not try, a rare event below its resolution, or a step whose proof is invalid but whose conclusion happens to be true. The line-by-line check of the new lemmas belongs to the other referee.

Report of 24 December 2026. Scripts and logs are in `offset/referee-v2-b/`. Labels:
- **CONSISTENT** gives the simulated value, the sample size and the proved bound.
- **VIOLATED** would say by how much and on which input. No item is VIOLATED.
- **NOT CHECKED** gives the reason.

## 1. Method

1. **Layout from the real prover.** For each dumped pair (S_h, S_{h+1}) at h = 2 to 5, I rebuilt z_h from the response cells of S_{h+1} and solved z_h[p] = Σ_r c_r · C_h[r·P + p] for the unknown masks. The solve is a least-squares problem per negacyclic frequency (`layout_recover.py`). Premise L passes a stage only if the recovered c_r round to ±1 vectors of weight 31 and the integer identity holds at every position. Two controls must fail: logical cells instead of committed cells, and a transposed row and position map.
2. **Independent simulator** (`sim.py`). It runs the edited prover F' from S_2 through L2, L3, L4, L5 and T at the real shapes, with offsets, range tests, caps and retries. I wrote it from hr.md Section 2, soundness-fprime.md Section 0 and completeness.md 2.1, not from v2.py.
3. **Inputs.** There are 15 S_2 inputs.
   - Seven real dumps: dense, const_64, dig64_pt_zero, digset_m16_0, single_one, reach_v4, zero.
   - Eight synthetic legal inputs:
     - every digit −8, the extreme of the alphabet: `ext_m8`;
     - every digit 7: `ext_p7`;
     - −8 and 7 alternating by logical index: `alt`;
     - random multiples of b/2 = 8: `mult_half`;
     - all cells equal to one random cell: `equal_rand`;
     - uniform: `uniform`;
     - zero: `zero`;
     - one nonzero cell: `sparse`.
   - The runs total 42,000 chains: 8,000 each for dense and ext_m8, 2,000 for each other input.
   - Each chain makes at least 8 L4 attempts, 8 L5 attempts and 4 T attempts, which gives per-attempt rates.
4. **Exact side computations.**
   - E z_{2,i}² under the colex law for every input (`ez2_exact.py`).
   - The packing algebra and A_j, and the colex sampler checked against `budget.PI` (`checks.py`).
   - Adversarial legal S_4 at L4 that F' cannot produce but Sections 7.2 and 7.3 quantify over: every cell equal to one spectrally concentrated vector, with E(S_4) just below E\*_4 (`adv_l4.py`).

## 2. Simplifications in the simulator

1. L0 and L1 are not simulated. S_2 is given, and ρ_0 and ρ_1 are added from the citation.
2. L2 and L3 masks use exact colex unranking of a uniform 98-bit rank with fair signs. The inclusion probabilities match `budget.PI` within sampling error: max |z| = 2.78 over 128 positions, n = 200,000 (`checks.log`).
3. The L4, L5 and T masks are uniform 31-subsets with fair signs, accepted when max_k |ĉ(k)| ≤ 13 in double precision. This is the predicate of refs/op_norm.rs without its certified indeterminate band. The simulated law is therefore uniform on A, not on I. The pool never fails. The acceptance rate is 0.791.
4. Field cells are drawn uniform on `field_range(b, depth)` with balanced digits, so they follow the exact law the proof uses.
5. Binary cells are i.i.d. uniform on {−1, 0}. The exact law, negative-binary digits of uniform images, differs by at most 99/2^32 per element.
6. Energies are extended. A chain that fails at L2 or L3 still runs on, so the energies after it are defined, as in Lemma 6.4.
7. The T payload uses Σ(9 + ⌊2|v|/256⌋) bits, an upper bound on the Rice code.
8. Sample sizes resolve rates down to about 10^-5. The 10^-18 tails are far below that resolution.

## 3. Premise L against code and dumps

| Claim of L | Check | Result |
|---|---|---|
| Fold z[p] = Σ_r c_r · S[r·P + p] over committed (packed) cells, with rows as blocks | Mask recovery on 6 dumps × 4 stages (L2 30×1024, L3 12×512, L4 8×256, L5 7×128) | Exact integer identity at every position in all 24 cases. Masks are ±1 with weight 31 (`layout_recover.log`). Both controls fail. |
| Packing is `pack_tensor_base_lift_i8_digits`, width 4, singles at [0,16) ∪ [64,80) | Read field_reduction.rs:362. Own matrix PK. Recovery succeeds only with committed = PK·logical | PKᵀPK = diag(w) with w_j = 1 iff j ≡ 0 (mod 4). PKPKᵀ is diagonal, so the pair coordinates are uncorrelated. |
| Response cell m·depth + d is digit d of element m, aligned by coefficient, low digit first | finalize.rs:769 (`balanced_decompose_centered_i32_i8_into`) and fold.rs:196. The recovery uses this map. | Confirmed. Any other map would break the exact identity. |
| Cell kinds of S_3, S_4, S_5 and S_T | `cellkinds.py` on 4 dumps | S_3 has response [0,3072), field [3072,5712), binary [5712,5904) and 240 zero cells. S_4 has [0,1024), [1024,1780), binary [1780,1972) and 76 zero cells. S_5 has [0,512) and [512,896). S_T has [0,256), [256,634) and 6 zero cells. All as L states. |
| 392 overlap: A_j = Σ_k w_k ω_{k−j} = 392 for all j | Own PK (`checks.log`) | {392} over all 128 shifts. |
| L4 and L5 filtered, L2 and L3 colex unfiltered | Recovered masks (`masks_opnorm.log`, `masks_colex.log`) | L4 and L5 op norms ≤ 12.97 < 13. L2 and L3 op norms reach 16.9, so they are unfiltered, and their colex ranks are < 2^98. L4 and L5 ranks reach 2^98.62 = C(128,31), the full shell. |
| Shapes (blocks, positions, digit bases, intervals) | Planner `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv` | Match completeness.md 2.1 and Section 2 of the note. C1 differs from the published plan only in the L5 cap, 1,603,011,704 = ⌈1.1 × 1,457,283,367⌉, with 73,231 bytes and key 2^44. |

**I found no layout discrepancy.** One limit remains. The dumps come from the un-offset prover, so they confirm the layout and not the offset semantics. Under F', the zero field cells seen in the `single_one` dump become uniform; the note's model already assumes this.

## 4. Protocol-level claims

- **Offset freshness.** soundness-fprime 1.4 and completeness 2.5 give the order and the keys.
  - u^(h) is keyed by the digest through the attempt's proof-of-work nonce, so it is fresh per fold-h attempt.
  - The T_h outer-chain offsets are keyed through fold h−1's proof-of-work nonce, and the E_h offsets are drawn before fold h's attempts. So the field cells of S_{h+1} are common to all fold-h attempts and are never read by fold-h admission.
  - The T_{h+1} offsets share u^(h)'s key under another tag. They are fresh per fold-h attempt and not read by its admission, so selection at L4 leaves them uniform.
  - This is what Lemma 5.2, Lemma 5.3 and Section 7.4 use. **CONSISTENT** by reading. I did not execute it, because F' is not implemented.
- **Policy and budget.** P_256 is completeness.md's P with 256 root phases and 4,096 tries at each of L1 to T. qmax.log row N = 256 gives 6,291,712 = 256·(1 + 6·4,096) attempts, 6,419,200 searches and 2^41.614 hash evaluations (2^42.022 under the code-only bound). The chain's retries at L4, L5 and T are a subset of P's. **CONSISTENT.**
  - v2.py prints the 2^41.614 and 2^42.022 figures as fixed text; it does not compute them. I matched them against qmax.log.

## 5. Proved bound against simulated value

Each simulated value below is the worst over the inputs unless stated otherwise. Sampling errors are standard errors. Full per-input output is in `referee-v2-b/analyze.log`.

| Quantity | Proved | Simulated (n) | Status |
|---|---:|---|---|
| ρ_2, L2 range per attempt | 0.008561 | 0 of 42,000 | CONSISTENT |
| π_3, L3 range | 0.119194 | 0.0900 ± 0.0064 (`alt`, 2,000). 0.0804 ± 0.0030 (`ext_m8`, 8,000). 0.0733 (dense, 8,000). 0.0635 (zero dump). | CONSISTENT (room about 30%) |
| E z_{2,i}² for every legal S_2 | 105,744.44 | exact: 105,744.4 at `ext_m8` (attained), at most 91,582 for the other synthetic inputs and at most 32,072 for the dumps | CONSISTENT (tight) |
| E Ξ = D | 1,210,582,240 | D + 11,651 ± 34,080 (pooled, 42,000) | CONSISTENT |
| sd(Ξ) | ≤ 7,418,961 | 6,984,285 ± 24,098 (pooled) | CONSISTENT (6% room) |
| E Q | ≤ 39,879,986 | 37,579,629 ± 302,399 (`ext_m8`). About 23.1M on the dumps. | CONSISTENT (6% room) |
| E‖z_3‖²_w | ≤ 1,250,462,226 | 1,248,138,192 ± 313,354 (`ext_m8`) | CONSISTENT (0.2% room) |
| sd(X) | ≤ 32,943,838 | at most 7.29M | CONSISTENT |
| E[H − ‖z_3‖²_w/1024] | ≤ 28,672 | about 19,060 (sd 1,240) | CONSISTENT |
| U + Φ_4: mean, sd (exact) | 22,252,608; 53,279 | 22,251,324; 53,384 (2,000) | CONSISTENT |
| E[E(S_4)] | ≤ 23,545,443 | 23,513,523 ± 668 (`ext_m8`). 23,491k to 23,497k on the dumps. | CONSISTENT |
| Pr[E(S_4) > E\*_4 = 24,558,998] | T_4in ≤ 0.0895 | 0 of 42,000. The maximum is 23,888,572 and the sd is 54k to 60k. | CONSISTENT |
| One L4 attempt admitted on a good S_4 | ≥ 0.018645 | 336,000 of 336,000. Adversarial S_4 at E ≈ E\*_4: 0.646 and 0.641 (20,000 each). | CONSISTENT |
| L4 range failure | ≤ ε(E\*_4) = 1.571·10^-4 | 0 of 336,000, and 0 of 40,000 adversarial | CONSISTENT |
| E‖z_4‖²/(31·E(S_4)) | 1 on I | 0.99988 to 1.00007. Adversarial: 0.988 ± 0.007 and 1.006 ± 0.007. | CONSISTENT |
| Selection ratio Pr_1[A'_4]/p | ≤ 1.3976 | 1.0000. The Lemma 5.3 identity holds on the adversarial S_4. | CONSISTENT |
| One L4 attempt with E(S_5) > E\*_5 | ≤ 1.049·10^-3 | 3 of 336,000 | CONSISTENT |
| Selected E(S_5) > E\*_5 | ≤ 1.467·10^-3 | 1 of 42,000 (`ext_p7`, 45,061,495) | CONSISTENT |
| E[E(S_5)] | ≤ μ_5 = 44,476,456 | 44,400k to 44,412k | CONSISTENT |
| L5 range failure per attempt | even ≤ 0.017913, odd ≤ 0.003846 | 42 of 336,000 = 1.25·10^-4, all at even positions | CONSISTENT |
| Pr[π_5(S_5) > θ_5] | ≤ 0.229 | 0 of 42,000. Each state is estimated from 8 attempts, which is crude. | CONSISTENT |
| L5 cap pass; L5 admission | ≥ 0.128; ≥ 0.001886 | 1.0; 0.99987 | CONSISTENT |
| E[E(S_T)]; Pr[E(S_T) > x_T] | ≤ 34,698,785; ≤ 1.2·10^-18 | 34,497k to 34,507k; 0 of 42,000, maximum 35,080,988 | CONSISTENT (the tail is NOT CHECKED at 10^-18) |
| T acceptance per attempt | ≥ 0.014281 | 168,000 of 168,000. The largest payload is 166,134 of 196,608 bits. | CONSISTENT |
| Per-chain failure B | ≤ 0.451488 | ρ_0 + ρ_1 (cited) plus the simulated L2-to-T failure: 0.0933 (`alt`), 0.0765 (dense) | CONSISTENT |

**The simulator agrees with the measured real prover.** The dense S_3 energy averages 22,741,562 over 8,000 chains, against a measured 22,703,581. The S_4, S_5 and S_T means are 23.50M, 44.40M and 34.50M, against measured per-run means of 23.43M, 44.39M and 34.51M. The offsets raise the simulated S_4 mean by about 0.07M over the un-offset measurement.

## 6. Rerun and recomputation

- `python3 -I -B v2.py` takes 81 s. Its output is identical to `v2.log` (`diff` is empty; `referee-v2-b/v2.rerun.log`).
- **Terms.** The 12 terms sum to 0.451487605665, within the printed B ≤ 0.451487606.
  - log2 B^256 = −293.694, and the smallest N with B^N ≤ 2^-128 is 112.
  - ε_pow = 2^-162.051 and ε_Z = 2^-121.44541.
  - The total is 2^-121.445409, which is below 2^-121.4454.
- **Spot recomputation** from the printed inputs matches: a_4, p_4, r̄_4, T_4ex = e^-76.4, x_5, p_5min, T_5ex, T_5in state, the T acceptance 0.014281 and the sum for E\*_4. Differences are at most 7·10^-8, from my use of the rounded ε(E\*_4).

## 7. Observations (none is a violation)

1. **The tight claims are attained or nearly attained, and correctly so.**
   - The worst-case E z_{2,i}² = 105,744.44 is attained exactly when every S_2 digit is −8.
   - At that input E Q and E‖z_3‖²_w come within 6% and 0.2% of their bounds.
   - So the bounds on these means are close to the best possible for S_2. The slack that carries the theorem sits elsewhere, in the Cantelli and Markov steps.
2. **Where the proved terms are far above simulation.**
   - T_4in is 0.0895, against 0 in 42,000; E\*_4 sits about 18 sd above the simulated mean.
   - The L5 state term is 0.229 (R7), against a simulated per-attempt L5 range rate of 1.25·10^-4.
   - π_3 is 0.119, against at most 0.090.
   - B is 0.4515, against at most 0.093. Nothing here is close.
3. **The note's own sampled check is consistent with mine.**
   - `sim_h.py` used uniform supports and a Gaussian S_2. Its sd(Ξ) of 6.88M and mean ‖z_3‖²_w of 1.2479·10^9 agree with my colex-law values: 6.98M, and 1.2481·10^9 at `ext_m8`.
4. **An early statistic of mine was wrong.** It took the max over i of a per-chain mean of z_2² and appeared to exceed 105,744. It was a max-of-noise artefact on inputs whose positions are identical, so I removed it. The exact computation is in `ez2_exact.log`.

## 8. NOT CHECKED

- ρ_0 and ρ_1, because L0 and L1 are not simulated. The g_k pool and the I-versus-A sandwich, because my pool never fails and my filter has no certified band. The encoding charge ε(E) beyond observing zero L4 range failures. H_F.
- Tails below about 10^-5: T_4ex, T_5ex, T_Tin, T_Tex and δ.
- The independence argument of Lemma 4.2 and the inclusion of Lemma 4.1. These are structural and cannot be simulated.
- The exact hr.md computations, annealed.c and finish.py, which I did not rerun. Their outputs entered only through v2.py, which I did rerun.
- Soundness of F' and Q_max admissibility.

## 9. Files and reproduction

All paths are under `offset/referee-v2-b/`. The Python is numpy in a scratch venv; the dumps are at `/tmp/akita-w6/runs/dump_*`.

| File | Content |
|---|---|
| `layout_recover.py`, `.log` | mask recovery: premise L on 6 dumps × 4 stages |
| `masks_opnorm.py`, `masks_colex.py`, `.log` | filter and colex law of the recovered masks |
| `cellkinds.py`, `.log` | cell kinds of S_3 to S_T |
| `sim.py`, `run.sh`, `out/*.json` (51 MB) | Monte Carlo, 168 jobs × 250 chains, seeds 1000+ and 2000+ |
| `analyze.py`, `analyze.log` | per-input comparison with the proved bounds |
| `ez2_exact.py`, `.log` | exact E z_2² per input |
| `checks.py`, `.log` | packing algebra, A_j, colex sampler, pooled Ξ, final-bound recomputation |
| `adv_l4.py`, `.log` | adversarial spectral S_4 at L4 |
| `v2.rerun.log`, `v2.rerun.time` | rerun of `completeness-v2/v2.py` |

```
sh run.sh                       # about 2 minutes on 28 cores
python -I -B analyze.py out > analyze.log
python -I -B checks.py out > checks.log
python -I -B adv_l4.py 20000 5 > adv_l4.log
python -I -B layout_recover.py /tmp/akita-w6/runs/dump_dense_s0/dump
```
