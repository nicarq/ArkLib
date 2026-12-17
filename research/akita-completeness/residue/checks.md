# Verification record

## Reproduction

From the research folder in the local fork, run the earlier [column](../columns/replay.sh) and [opening](../excess/replay.sh) checks to rebuild their inputs, then run the following.

~~~sh
bash residue/replay.sh
~~~

The [script](replay.sh) creates a private temporary directory, recompiles the Lean modules against the fork's Mathlib package, checks their axiom lists, and regenerates the reference inputs and the two additional placements from [the window calculation](../shifts/README.md). It reconstructs all 13 physical L2 inputs, L3 fixtures and opening bases. It checks the [archived hashes](../shifts/hashes.tsv), verifies the minors and the coordinates claimed constant, then runs [rotations.cpp](rotations.cpp) and [condition.py](condition.py). It matches the [output table](results.tsv), including a digest of 512 rows of integer results per input. See [the replay log](replay.log).

The file containing L3 cells serves as a fixture for the fixed image energies. In the averaged-point calculation, the only physical cell values read by the cost calculation from that file are slots 3312 through 5711. The other inputs are the physical $S_2$, certified bases from $S_2$ and public schedule constants. For the fixed-point comparison it also reads slots 3072 through 3311. The fixture hash authenticates all slots in either case.

## What Lean checks

[Layers.lean](Layers.lean) proves the elementary symmetric sum inequality and the averaged product bound. It verifies that the leading layer covers the rare shorter layers under the endpoint and cost inequalities. [Charge.lean](Charge.lean) proves the sign transform, square difference inequality, clipped twelfth-moment estimate, centering and mixed-moment identity with upper bounds, the energy split, both quadratic price inequalities, a weighted probability estimate and the retry recurrence. Lean 4.36.0 compiled these files with warnings as errors. [The audit](AuditResidue.lean) lists 21 theorems. [Axiom output](axioms.log) contains only the standard axioms.

The [full derivation](argument.md) still uses a written argument and executable arithmetic. The Lean checks do not formally verify the colex sampler correspondence, physical layout, complete Fourier reduction, programs, numerical outputs or their composition into the final probability statement. The main ArkLib validation runs separately because this is a private research archive.

## Numerical checks

* [verify.py](verify.py) recomputes the complete decomposition of $2^{98}$ ranks, checks all 128 single-site and 8,128 pair probabilities, and bounds the short-layer contribution by rational powers. At the convexity endpoint it uses 20 Taylor terms after the constant, bounding the rest by the first omitted term divided by one minus the maximum subsequent ratio.
* It calls the [integer interval cosine table](../digits/spectrum.py) for all distances, using exact quadrantal values. It transforms the two digit functions on each parity separately, with both sine and cosine components. On the even low grid it also computes the signed coefficients exactly over $\mathbb Q(\sqrt2)$. It exhausts the 4,096 passing digit triples for each of seven middle lines and the high inequality.
* The rotation engine accumulates squared inner products with orbit weights. Its largest absolute dot product is bounded by $3840\cdot16^2$ and the sum of weights is $448^2$, so the squared total fits a signed 64-bit integer. The scaled attenuation lookup at index $m$ rounds up $10^9(1000/1001)^m$, which upper bounds $10^9 e^{-m/1000}$. Exponents are rounded down and indices capped at 40,000. The first harmonic lower bound rounds down at each multiplication by $99969/100000$. These rounding directions remain valid after scaling back.
* During the replay a separate Python calculation at one pair per input checks the trace upper bound by trying all four rotation classes. It checks the weighted squared Gram sum using all 128 lags in each direction. It zeros all non-image slots and checks that the averaged fixed energy stays unchanged. It also checks the partial-opening mean and moment corrections, the price inequalities on boundary cases and the final upward rounding on all 26 entries. This is a partial independent cross-check of the C++ calculations.
* The column choices are made before the masks or the point. Eight inputs use raw middle bounds. Five use the joint residue method. No search result needs to be optimal to certify its upper bound. The selection of diagnostic inputs makes no claim about how likely a prefix is in an honest execution.

## Literature search

The [Graphify records](graph.json) preserve the query, frozen snapshot, matched claim and page links. The pages gave useful comparisons for the proof design.

* [Practical Product Proofs for Lattice Commitments](https://eprint.iacr.org/2020/517) ([p. 9](http://192.168.1.112:8765/v1/papers/2020/517/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9)) analyzes challenge residues with Fourier methods. Its independent coefficient example prompted the sign calculation here. The fixed number of selected coefficients requires a separate averaging step.
* [Tight Indistinguishability Bounds for the XOR of Independent Random Permutations by Fourier Analysis](https://eprint.iacr.org/2024/338) ([p. 5](http://192.168.1.112:8765/v1/papers/2024/338/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5)) relates sampling without replacement to the size and aggregate weight of Fourier coefficients. Here the needed average is over a truncated family of subsets. The product inequality and the correction for short layers were derived for that sampler.
* [Rare-Event Decorrelation for Linear Tests of Low-Complexity Pseudorandom Functions](https://eprint.iacr.org/2026/2357) ([p. 15](http://192.168.1.112:8765/v1/papers/2026/2357/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15)) makes the independence hypotheses behind low-order tests explicit. Those hypotheses need not hold for repeated rows. We retain both frequencies in the same cosine product, including across digit planes.
* [Formally Verified Correctness Bounds for Lattice-Based Cryptography](https://eprint.iacr.org/2025/1562) ([p. 10](http://192.168.1.112:8765/v1/papers/2025/1562/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10)) separates distribution combiners and rounding error and discusses preservation of probability mass. Here only nonnegative test costs are rounded outwards. They are upper bounds, so the computation never needs to normalize an approximate probability table.

The distinction between exact independence and bounding a specified family of tests also motivated the calculation. See [Naor and Naor, Small-Bias Probability Spaces](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bias.pdf#page=1). No pseudorandomness theorem from these references is assumed for the Akita witnesses.
