# Shared randomness in two L3 columns

The full honest-completeness statement at **73,231 bytes remains open**. Fix any admitted root and ordinary query before the shared setup in the [direct fp32 experiment](../historymass/README.md#experiment). The target here is $B=\Pr[R_3,p_*=0]$, reaching L3 with no positive pass floor from the six sufficient tests. An honest search can still succeed there. The proposed $0.004$ budget concerns $B$ alone.

## What the calculation removes

The [previous two-column criterion](../exteriorlaw/pairs.md) required the ordered covariance of two nonlinear clipped costs. We give an alternative sufficient criterion for an image choice made before the fresh L2 proposal. It keeps both columns on **one** draw of the same 30 masks and the same point. The certified calculation has three parts.

1. [Signed terms](signed.md) give a group bound for arbitrary linear weights and a direct, weaker upper bound on $B$ at each qualifying history. A finite example shows why even zero signed covariance does not settle the clipped cost.
2. [A polynomial upper bound](reduction.md) pays separately for the signed middle remainder and the raw high term. It reduces the remaining probability question to covariance of **squares**. This step covers all real values between price bins and the clipping boundary.
3. [The common opening and mixed terms](shared.md) have explicit bounds, including repeated opening blocks. Only two mask statistics remain in the covariance criterion. They use the low digit and the first harmonic of the carried middle digit.

No lower bound on root rank is used. The calculations require deterministic inequalities at the earlier history. We have not proved how often an arbitrary honest input satisfies them.

## Remaining probability question

At a reached prefix $h$ before L2, let $X_j$ be the centered low proxy and $A_j$ the first middle harmonic with the actual carry. Define
$$
 U_j=(X_j^2+2X_j A_j)/10^6,\qquad V_j=A_j^2/10^6.
$$
For fixed nonnegative [price weights](reduction.md#the-price-majorant) $c_j$, let
$$
 C_{UV}(h)=\frac1{512^2}\sum_{j\ne l}c_jc_l
 \left(\operatorname{Cov}_h(U_j,U_l)+\operatorname{Cov}_h(V_j,V_l)\right).
$$
All covariances are over a raw proposal. The sum uses ordered pairs and includes negative terms. It excludes the same column. The same physical row can occur in different roles in two columns.

Write $G$ for [eligibility](reduction.md#averaging-over-honest-histories), $r(h)>0$ for the remaining gap there. The following two inequalities together imply $B<0.004$.
$$
 \Pr[R_2,\neg G]\le0.0004,\qquad
 \int_{R_2,G}\frac{C_{UV}(h)-0.000206}{r(h)}\,d\Pr(h)\le0.
$$
**Both remain to be proved.** A pointwise upper bound of 206 parts per million on $C_{UV}$ is sufficient. Neither the conditional bounds below nor the opening and mixed allowances measure this unknown value. The weighting allows rare large correlations when offset by other histories.

A useful next calculation is to bound $C_{UV}$ directly under the shared masks. Four first harmonics can use the [three matchings](../harmonics/argument.md#four-first-harmonics) across two columns. For $U$, products of two low squares involve up to four distinct low rows split between columns. The within-column [parity computation](../powers/argument.md#the-character-error) alone does not certify their joint distances. In particular one cannot import a minimum from each column separately into the XOR of their rows.

## Checks on six reconstructed histories

All columns share the same masks. All six prefixes use one earlier tape. These are deterministic checks, with no sampling estimate over earlier histories. The first two numeric columns are upper bounds in parts per million for $B$ **given that particular prefix** before L2. They require no outstanding covariance estimate. The last three columns use units of $10^{-6}$ of the new normalized variance, a different scale. The last column gives a sufficient allowance for $C_{UV}$ after charging 10 ppm for the opening and the calculated mixed correction. All lower allowances are rounded down.

| Prefix | [Prior](../exteriorlaw/prefix.log) | [Signed bound](tail.log) | [Opening](projected.log) | [Mixed](mixed.log) | Sufficient for $C_{UV}$ |
|---|---:|---:|---:|---:|---:|
| separate | 13,496 | 12,677 | 2.452 | 3.044 | 222 |
| two | 13,550 | 12,752 | 7.423 | 3.042 | 225 |
| repeat | 13,299 | 12,506 | 9.894 | 2.999 | 243 |
| constant | 13,329 | 12,550 | 2.424 | 3.015 | 238 |
| alternating | 13,639 | 12,829 | 2.427 | 3.015 | 233 |
| field | 13,734 | 12,861 | 2.441 | 3.045 | 220 |

## Reproduction and scope

Run `bash pairmass/replay.sh --local` from the research directory with the ArkLib Lean 4.36 packages available. Without `--local` the script also runs the preceding research chain. The local path rebuilds the six prefixes, computes lag bounds for 23,040 pairs, checks the history and price certificates and compares the [axiom list](axioms.log) for 22 [Lean lemmas](PairMass.lean). [Controls](checks.py) test 6,561 ternary additions, a dependent pair and 23,040 real price samples. The proof of coverage uses [integer inequalities](quadratic.py) on full intervals. [Optional weight search](propose.py) uses SciPy and NumPy and reads the reconstructed `levels.txt`. Replay uses the stored integer weights and does not trust the numerical optimizer.

Lean covers the finite sum, scalar inequalities, pricing steps and averaging implications under the stated hypotheses. The character estimates, layouts, numerical arrays and their connection to the prover still include written arguments and executable certificates. These are local research files outside the production library. The [remaining L4 tail](../historymass/README.md#what-remains) is separate. No prover, verifier, public parameter, encoding, nonce limit or setup rule changes.

## IACR and Graphify reading

The [search record](graph.json) includes claim IDs, queries, PDF hashes and the frozen 12,001-paper snapshot. I checked the retrieved pages against the corresponding PDF hashes. These are methodological leads. The numerical estimates above come from the Akita calculations.

* [A Critique on Average-Case Noise Analysis in RLWE-Based Homomorphic Encryption](https://eprint.iacr.org/2025/1036), [indexed page 4](http://192.168.1.112:8765/v1/papers/2025/1036/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=4). Theorem 4.1 separates off-diagonal coefficient covariance from the fourth moment of a product of Gaussian polynomials. This suggested testing the signed implication before using it for squares. Akita has a different mask law.
* [From Dependent Ciphertexts to Sharp Bounds for Polynomial Evaluation in BGV](https://eprint.iacr.org/2026/2869), [indexed page 14](http://192.168.1.112:8765/v1/papers/2026/2869/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=14). Proposition 3 uses a square-root cross term for dependent summands. We use the same general inequality between groups after exploiting exact sign cancellation inside groups.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146), [indexed page 12](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=12). The argument for several outputs uses independent rows. Only the single-row reasoning transfers directly here.
* [On the Expected Number of Iterations in ML-DSA Signing: A Complete Accounting of the Rejection Conditions](https://eprint.iacr.org/2026/2456), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/2456/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=9). The rejection calculation distinguishes the sum of per-coordinate tails from the product formula under independence. We apply the selection comparison once to the event for the entire proposal.
* [A Primer on Dependency in Polynomial Product: Identify, Exploit, and Trim](https://eprint.iacr.org/2026/802), [indexed page 1](http://192.168.1.112:8765/v1/papers/2026/802/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=1). The introductory discussion of convolution dependence motivates retaining common coefficients in every pair of columns.
