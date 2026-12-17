# Checks and source notes

## Reproduce the numbers

Run the [earlier replay](../residue/replay.sh) to check the baseline independently. From the private research folder in the local ArkLib checkout run the following.

~~~sh
bash powers/replay.sh
~~~

The [new replay](replay.sh) creates a private temporary directory. It recompiles the Lean files, regenerates the 13 saved inputs and compares every original moment digest with the previous [table](../residue/results.tsv). It verifies the archived input hashes and the opening bases used for the shared-point correction. The new spectral and parity calculations are run on six fixed cases. The other seven use the raw and cap options alone. These are choices of mathematical estimates, with no change to the prover.

[results.tsv](results.tsv) contains each input's previous and current bound in parts per million rounded upward, the fixed price sum and penalty sum, counts by choice, and SHA-256 digests of the optional parity and spectral tables and the final 512 choices. The replay diffs the entire result, including the hashes. See [the recorded output](replay.log).

## Scope of verification

[AuditPowers.lean](AuditPowers.lean) checks 14 statements with Lean 4.36.0 and warnings as errors. [The output](axioms.log) reports only standard axioms.

* [Powers.lean](Powers.lean) proves interpolation for a weighted sum of exponentials of affine functions between certified endpoints, the retained-site loss inequality under the stated gap limits, the edge-pattern inequalities under joint inclusion bounds, the final raw fourth-moment algebra, the second and fourth norm bounds, and the independent fourth-moment combination step.
* [FourthPrice.lean](FourthPrice.lean) proves the quartic tangent inequality, the minimum bound for a bracket satisfying the two derivative conditions, the scaled step-price inequality, and the shared-point correction under the displayed moment hypotheses.

The [mathematical derivation](argument.md) supplies the application of these lemmas. The partition of sign terms by edges, the XOR subset count, the Fourier reductions, and the connection of the numerical certificates to the actual experiment remain written mathematics and executable arithmetic. The combined conditional bound is not an end-to-end Lean theorem. ArkLib's main validation and axiom sweep run separately from these research modules.

## Arithmetic and cross-checks

* [constants.py](constants.py) enumerates all 30 colex layers and checks their one- through four-site inclusion bounds. For the product envelope it checks every distinct breakpoint and both endpoints of the second coordinate. It encloses each exponential by scaling the argument down by 64, using a rational Taylor series through degree 20 with a geometric tail bound, then taking the 64th power. It uses reciprocal bounds for negative arguments and rounds upward again before forming the sum.
* The same check uses the [integer trigonometric intervals](../digits/spectrum.py) for both parity grids. It verifies the signs, real and imaginary bounds, mass bounds, the cosine loss and log tables in [fees.txt](fees.txt), and the independent fourth moments. It generates every ordered quadruple of edges on four labelled vertices, discards odd degrees and counts the multiplicities.
* [spectral.cpp](spectral.cpp) reuses the earlier [rotation kernel](../residue/rotations.cpp). The replay extracts the functions before the old entry point and makes the first high frequency a template argument with the original default of three. The new use at four separates the third harmonic. It uses the existing upper table for negative exponents. For the first harmonic it rounds the negative log exponent up to thousandths and multiplies down by .999 at each step. The phase costs before deletion sum to at most $3840\cdot10^5$, within a signed 32-bit integer.
* [parity.cpp](parity.cpp) uses exact 64-bit XOR and population counts. The histogram totals before normalization fit 64 bits, since each order has at most $2\cdot256^3$ representatives and each orbit weight is at most 2048. It uses 128-bit unsigned products for the scaled sums. The attenuation table rounds $(1000/1001)^m$ upward at scale $10^{12}$ after flooring the nonnegative exponent in thousandths and capping the index at 70,000. These steps increase the estimate. Each normalized result rounds up.
* [review.py](review.py) enumerates all anchored subsets of sizes one through three on one pair per advanced input, and all anchored quadruples on one pair of the six-block input. It uses Python integers for complete parity vectors. Anchoring any member counts a size-$d$ subset $d$ times. This provides a direct cross-check of the smallest-gap enumeration. It compares a lower rounded sum to the C++ upper bound. This partial check does not independently regenerate every parity or spectral table.
* For every selected column the checker verifies the price bound at every later relevant capacity using an independent rational tangent. For $y^4$ use the tangent $4r^3y-3r^4$ at a nonnegative $r$. Substitute $y\ge g-x$ and minimize the resulting quadratic in $x$ exactly with the cap. A grid of spacing $2^{-20}$ is used only to choose $r$. The inequality is valid for any such value. This check avoids relying on the optimizing routine's integer bracket. It verifies all penalty sums and final upward rounding.

## What the literature contributed

These [Graphify matches](graph.json) include the original queries, frozen snapshot, matched claims and PDF digests. The linked pages were read in the hash-checked local PDFs.

* [Lova: Lattice-Based Folding Scheme from Unstructured Lattices](https://eprint.iacr.org/2024/1964) ([p. 19](http://192.168.1.112:8765/v1/papers/2024/1964/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=19)) uses a probabilistic folded-witness bound to reduce a worst-case proof-size cost. Its Bernoulli count does not describe our masks. We kept the actual number of selected sites fixed and counted how often specified sites occur.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146) ([p. 27](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=27)) tracks surviving moment terms for a random projection. That suggested grouping our degree-four expansion by even vertex patterns. Here the coefficients are coupled through fixed-weight supports. The common probability on each vertex set is essential.
* [A Critique on Average-Case Noise Analysis in RLWE-Based Homomorphic Encryption](https://eprint.iacr.org/2025/1036) ([p. 4](http://192.168.1.112:8765/v1/papers/2025/1036/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4)) discusses how assuming independent product coefficients can understate noise and distinguishes shared sources of dependence. The calculation here keeps the actual setup images fixed and uses the same character product across rows.
* [Thorns in Polynomial Convolution: Correlation, Large Deviations, and Applications](https://eprint.iacr.org/2026/1022) ([p. 17](http://192.168.1.112:8765/v1/papers/2026/1022/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=17)) analyzes convolution under independent Gaussian inputs. Its spherical argument requires hypotheses that need not hold for a fixed physical witness. We used the exact integer rotation structure and did not transfer a Gaussian limit.

[Tight Chernoff-Like Bounds Under Limited Independence, p. 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol245-approx-random2022/LIPIcs.APPROX-RANDOM.2022.15/LIPIcs.APPROX-RANDOM.2022.15.pdf#page=2) gives a useful comparison for moment estimates under limited independence. Our proof replaces independence of four output rows by an explicit Fourier error for each possible parity subset.
