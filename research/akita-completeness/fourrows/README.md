# Fourth-order dependence of low rows

For the [unchanged direct fp32 experiment](../historymass/README.md#experiment), the **low-row part** of the two-column calculation costs at most **one part per million plus a residual**. This holds for any admitted root and ordinary query fixed before the shared setup. The residual is bounded below the required price for [several classes including rank one](projection.md#scope-and-controls). A uniform estimate on it is open. The proof still uses **73,231 bytes**.

## Result and scale

Use $X_j$ for the centered low digit energy and $A_j$ for the first harmonic of the carried middle digit. Under one raw L2 draw let
$$
 U_j=(X_j^2+2X_j A_j)/10^6,\qquad V_j=A_j^2/10^6 .
$$
Let $C_U,C_V$ be the two ordered, weighted off-diagonal sums defined in [the preceding reduction](../pairmass/README.md#remaining-probability-question). These are covariances conditional on the reached prefix $h$. Keep the actual price weights $c_j$ from a permitted image choice fixed before that raw draw. Let $G$ be the [earlier eligibility test](../pairmass/reduction.md#averaging-over-honest-histories), $r$ its positive remaining gap, and $R_2$ arrival before L2 attempts.

The [new inequality](residual.md#integrated-inequality) is
$$
 \boxed{\displaystyle\int_{R_2,G}\frac{|C_U(h)|}{r(h)}\,d\Pr(h)
 \le 10^{-6}+\Xi .}
$$
Here $\Xi$ charges only terms where a local projection is missing and a direct estimate from the realized rows exceeds its allowance. It uses the original reached subprobability. This measures a contribution to an integrated covariance expression. It is neither the probability of rejection nor the total completeness loss.

There is a sharper [projection-only version](moments.md#centering-and-integration). With at least $g$ qualifying blocks among five per term, $H_{jl}$, the following are upper bounds in parts per million. The first column integrates the absolute conditional covariance for a fixed distinct pair over $R_2,H_{jl}$. The second also permits the price weights, the gap and any further restriction to $G$. The same second bound covers the ordered average with the respective pair indicators.

| Required blocks $g$ | Absolute covariance | Weighted contribution |
|---:|---:|---:|
| 3 | 0.131458 | 0.850440 |
| 4 | 0.001708 | 0.011048 |
| 5 | 0.000808 | 0.005222 |

These are upper bounds over histories. No pointwise decorrelation at each fixed prefix is asserted. The [five-block controls](layout.log) are deterministic examples. Separate [rank estimates](projection.md#small-changes-in-one-tape-direction) establish frequency bounds across random tape draws under their stated hypotheses.

## What makes the estimate work

* Combine equal outputs first. Separate the parity-dependent constant before averaging. The other terms have at most four low or leading rows, with a single shared sign product.
* For each term choose just [one cell](projection.md#one-cell-at-a-time) whose 128 raw words are free given the necessary local observations. Three usable blocks among [seven early and five late](projection.md#seven-more-blocks-before-the-setup-is-exposed) suffice. Which three can vary with the term. No independence between projected blocks is needed.
* At two rotations in the chosen cell, condition on packed parities. The remaining two residue bits of each physical entry are independent on the comparison grid. Each entry then appears at most twice. Pure parity terms have a separate calculation at the three lags where packing partners can meet.
* For an unprojected term use its [actual phase loss or support bias](residual.md#direct-tests-on-a-realized-prefix). Only excess over the allowance enters $\Xi$. A term whose XOR contains at least 28 ones and zeros in one block, for instance, needs no further charge for the support parity bias.

## Consequence for the six tests

Write $B=\Pr[R_3,p_*=0]$ for reaching L3 and obtaining no positive pass floor from the six sufficient tests. An honest proof can succeed on this event. The preceding reduction and [hybridBudget](FourRows.lean) imply $B<0.004$ if
$$
 \Pr[R_2,\neg G]\le.0004,\qquad \Xi\le 2\cdot10^{-7},\qquad
 \int_{R_2,G}\frac{C_V(h)-.000206}{r(h)}\,d\Pr(h)\le0.
$$
Indeed the upper bound is $.0004+(200/199)(.00358+(17900/11063)(10^{-6}+2\cdot10^{-7}))$. For the [listed root classes](projection.md#scope-and-controls) the middle condition follows using the [fourth charge cap](residual.md#integrated-inequality) on eligible histories. Equivalently one may include failures of that certificate in the first condition. For arbitrary roots none of these three bounds has been proved in general. The [remaining L4 tail](../historymass/README.md#what-remains) is separate.

The next unrestricted case is a root with many inactive late products and large response energy elsewhere. Count the weighted residual of its actual parity relations and compare it to the eligibility test, since all-zero late bands cannot meet a universal projection hypothesis. The first-harmonic square $C_V$ needs its own calculation. A term with four leading labels lacks the low frequency step used here.

## Verification

Run `bash fourrows/replay.sh --local` from the research directory with Python 3.10 or later, C++17 with 128-bit integers, Lean 4.36.0 and the matching built Mathlib. Omitting `--local` also invokes the preceding research chain.

* [32 Lean lemmas](FourRows.lean) cover selection, the tangent bound, finite sums, the determinant root count, centering costs and scalar budget implications. The [axiom list](axioms.log) is checked by name.
* [Directed arithmetic](moments.py) and [controls](controls.py) check the kernel bounds, 65 cosine prices, all 16,256 nontrivial ordered rotation pairs per cell, all 261,632 ordered column pairs, and small exact support laws.
* [Projection checks](projection.py) enumerate 1,275 local row subsets per factor and verify the exception arithmetic. The [layout control](layout.sh) rebuilds six histories, checks 75,264 cells and tests 144 nine-row matrices across the two degree-1,024 fields.

The complete probabilistic argument is written mathematics with partial Lean and executable checks. The production ArkLib axiom sweep does not certify this research directory. The prover, verifier, setup, proof encoding and retry limits are unchanged.

## Reading from IACR Search and Graphify

The [local record](graph.json) gives the claim identifiers, indexed pages, snapshot and PDF hashes for two leads from eight searches. The indexed pages were checked against their archived PDFs. They motivated choices of proof technique. The estimates above were derived for this experiment.

* [High-Precision Lewis Weights via Fourth-Moment Control and Local Bregman Acceleration](https://eprint.iacr.org/2026/1797), [indexed page 2](http://192.168.1.112:8765/v1/papers/2026/1797/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=2). The use of a lifted Gram matrix with a row-sum estimate suggested pricing the aggregate of the degree-two observables.
* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 12](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=12). The local property tested on small sets of vectors suggested exposing the few rows actually read by one term. The projection here is established by direct linear algebra and counting.
* [A Tail Bound for Read-k Families of Functions](https://arxiv.org/abs/1205.1478) gives background on limited reads. The finite product inequality needed here has a short coordinate-by-coordinate proof in [the moment calculation](moments.md#the-first-estimate).
