# Conditional L3 bounds on the six classzero histories

All six earlier misses now satisfy the [fixed conditional trial](../collective/support.md#a-direct-trial-at-one-history). This brings coverage from **64 to 70 of 70** archived entries, including two duplicates and the zero-root shortcut. There are 68 distinct image arrays. The [direct 30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94) remains at **73,231 bytes**. The changes concern only the analysis. The setup, witness, shared signs, opening, mask law, retry counts and verifier are unchanged.

The trial fixes a reached L2 history and bounds the probability of reaching L3 and exhausting all 4,096 attempts there. Under the [raw-draw, first-passing and moment hypotheses](../collective/README.md#from-the-l2-history-to-an-affine-inequality), a total price strictly below $510.3616$ billion gives
$$
 \Pr[H_3\mid h_2]\le 3997/10^6+(623/625)^{4096}<0.004 .
$$
The following [integer results](replay.log) are in billions of price units, rounded to six places. The checks use the unrounded sums.

| L2 history | Before | After | Margin |
|---|---:|---:|---:|
| `classzero0_s0` | 552.520386 | 508.481543 | 1.880057 |
| `classzero0_s1` | 550.083270 | 505.348749 | 5.012851 |
| `classzero0_s2` | 545.653267 | 502.159666 | 8.201934 |
| `classzero0_s3` | 552.176867 | 507.498745 | 2.862855 |
| `classzero0_s4` | 551.320306 | 507.279154 | 3.082446 |
| `classzero3_s0` | 521.417533 | 493.346964 | 17.014636 |

Each entry fixes one setup and one early history for a [structured root](../columnlaw/roots/families.py). This calculation gives no frequency estimate over all setups for that root. The archive includes synthetic inputs and repeated histories. The [unconditional target for arbitrary honest requests](../collective/README.md) and the later folds remain open.

## What changed

The old calculation kept the contribution of cancelling pairs to the third moment and discarded a large contribution of the same sign. When the first middle harmonic has a large negative mean, this overprices a shift toward the mean. The new calculation uses three estimates together.

1. The [mask comparison](proof.md#the-mask-comparison) bounds products of cosines by checking the probability of avoiding a set of sites. It retains all 128 translations when computing the second and fourth moments.
2. The [third moment](proof.md#keeping-the-uncancelled-triples) keeps the additional positive contribution to $-\mathbb E A^3$ from triples without cancellation. This reduces the bound on $\mathbb E(A+s)^4$ at a positive shift $s$.
3. The [mixed cubic term](proof.md#the-shifted-mixed-term) keeps the low-digit sign estimate after the shift. The low and middle digits continue to use the same mask.

For example, on `classzero0_s0` at middle pair 30, the [independent control](control.log) compares the upper bounds on $\|X+A+1086\|_4$. The previous ceiling is 2,317 and the new one is 1,627. The trial still chooses the best admissible bound for each physical column.

We offered the extra estimates on the 128 pairs of each missed history with archived mean lower bound $\gamma>200$. This selects 768 of the 3,072 pairs, before the prospective L2 draw. The threshold limits computation. Every other column keeps its old options, and any earlier valid estimate can always be used. The selection has no statistical interpretation.

## Verification

From the ArkLib checkout with built Mathlib packages, Lean 4.36.0, Python 3.10 or later, NumPy and a C++20 compiler supporting 128-bit integers, run

```sh
bash research/akita-completeness/collective/check.sh
bash research/akita-completeness/middlebound/check.sh
```

Set `PYTHON` to a Python executable with NumPy if needed. Pass the absolute staged directory from [the previous reconstruction](../columnlaw/exact/fixtures.py) to the second command to regenerate the compressed [selected pairs](selected.bin.xz) and verify byte identity and [input digests](sources.log).

* The first command reproduces the 64 earlier passes. [replay.py](replay.py) requires precisely the other six to be missing, reconstructs their old prices, and checks the full 512-column comparison on each one. The zero-root proof remains separate.
* [Avoidance.lean](Avoidance.lean) and [Middle.lean](Middle.lean) cover the extension from sets to arbitrary weights, the exponential comparison, the lower bound on the retained mass contribution, the cancellation correction, three moment identities and two shift inequalities. [Audit.lean](Audit.lean) checks 11 new and five reused lemmas with [only standard Lean axioms](axioms.log).
* [envelopes.py](envelopes.py) checks the finite mask counts and trigonometric inequalities with rational arithmetic. A stronger claim obtained by increasing the first rate by 0.0001 fails as expected.
* [crosscheck.py](crosscheck.py) checks 9,216 weighted rotation sums over all 768 input pairs. It also compares the largest-$\gamma$ pair in each history with a direct matrix calculation of both price sums, a histogram convolution for the triple loss and a replay of the existing mean estimator. These checks caught an initial exchange of residues one and three, corrected before the reported replay. The compiled reader rejects truncated and out-of-range data.

The Lean audit does not check the full sampler, the native calculator or its input reconstruction. The [written argument](proof.md) connects the lemmas and arithmetic certificates, assuming the [existing Fourier, opening and moment bounds](../columnlaw/exact/exact.md). Those inputs include outward-rounded numerical calculations.

## Literature search

The [Graphify record](graph.json) gives the queries, frozen claim IDs, pages and verified PDF hashes. None of these papers proves a distribution theorem for the Akita witness.

* [Exact Error Analysis for Blind Rotation](https://eprint.iacr.org/2026/269), [page 60](http://192.168.1.112:8765/v1/papers/2026/269/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=60), computes a common bound from pointwise digit statistics. Here the pointwise estimates precede integration over shared supports.
* [A Note on the Pseudorandomness of Low-Degree Polynomials over the Integers](https://eprint.iacr.org/2021/1415), [page 18](http://192.168.1.112:8765/v1/papers/2021/1415/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=18), separates even and odd powers under symmetry. Only the auxiliary signs in our product expansion need that independence.
* [Succinct Shortness Check](https://eprint.iacr.org/2026/2146), [page 14](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=14), explains the role of fourth moments in a variance-based completeness bound. Its independent projection rows are unavailable here.
* [Mean compensation in TFHE](https://eprint.iacr.org/2025/809), [page 17](http://192.168.1.112:8765/v1/papers/2025/809/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=17), distinguishes a change in mean from a change in variance. We keep the same random variable and change the center in a moment inequality.
* [Harvey and Olver on pipage rounding](https://www.cs.ubc.ca/~nickhar/papers/SpectralTrees/SpectralTrees.pdf#page=3) discuss negative cylinder dependence. Our test proves a one-sided avoidance bound against explicitly chosen comparison rates. It needs no full negative association assumption.
