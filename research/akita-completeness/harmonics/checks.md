# Verification and sources

## Reproduction

From the private research directory in the local ArkLib checkout with the populated package cache, run

~~~sh
bash harmonics/replay.sh
bash harmonics/pairs.sh
~~~

[The replay](replay.sh) works in a private temporary directory. It uses the earlier input generator, opening bases, [digit and colex checks](../powers/constants.py), rotation code and [price table](../columns/table.txt). It verifies the previous hashes of each physical input and witness, opening basis and old moment table. On the six designated cases it also regenerates both previous spectral tables and checks their hashes. It builds the new kernels with C++17 and warnings as errors, and checks the new Lean files with Lean 4.36.0 and warnings as errors. The output must match both committed result tables, including digests of numerical tables and chosen policies.

The [tighter bound](results.tsv) uses a price ratio chosen per prefix. The [degree-six table](six.tsv) uses one fixed slope to choose offers locally. Both tables show upward rounding to parts per million. See [the replay log](replay.log). The earlier [powers replay](../powers/replay.sh) and [residue replay](../residue/replay.sh) independently test the reused ingredients.

## What Lean covers

[AuditHarmonic.lean](AuditHarmonic.lean) prints the axioms of 24 statements. Each [axiom list](axioms.log) contains only propext, Classical.choice and Quot.sound.

* [Harmonic.lean](Harmonic.lean) proves the quartic loss inequality, the average over three matchings via exponential supporting lines, the scalar cubic saving and shift formulas under the moment hypotheses, a finite mixed-moment Cauchy–Schwarz inequality, a distance gap and the residual fourth-power inequality.
* [TraceCost.lean](TraceCost.lean) proves the scalar estimates for deleting a diagonal, the signed cycle bounds under the inclusion interval, and the final raw fourth-moment and scaling inequalities given their stated trace and graph bounds.
* [SixColumns.lean](SixColumns.lean) verifies the multiplier is nonnegative for all nonnegative fixed costs, the polynomial identity, the price inequality from the two scalar hypotheses, its exact expansion over ordered columns and a weighted finite sum bound.

The [pair-budget replay](pairs.sh) checks [10 more statements](AuditPairs.lean) with the same Lean version and warning policy. All [10 axiom lists](pairs.axioms) contain only the same three standard axioms. [PairBudget.lean](PairBudget.lean) proves the two-moment sufficient condition in the original price units, for a finite probability law satisfying its pointwise price and aggregate moment hypotheses. [pairs.py](pairs.py) checks the thresholds exactly and enumerates all 262,144 ordered pairs of columns to count shared response pairs. The [pair log](pairs.log) reproduces the [one-prefix cost table](pairs.tsv) from the local policy sums. The two moments across earlier honest folds remain open.

The [probability derivation](argument.md) and [interpretation of the expansion](averaging.md) connect these statements. The colex rotation argument, the combinatorial and spectral reductions, the trace interpretation and the link from the numerical certificates to honest execution still use written mathematics. No end-to-end Lean completeness theorem is claimed. ArkLib's production validation and axiom sweep are separate from this archive.

## Arithmetic checks and limitations

* [accuracy.py](accuracy.py) checks the 30 layers, the five partitions of four sites, the quartic and squared-distance lower bounds for cosine loss and both parity grids. It uses outward integer trigonometric intervals from [spectrum.py](../digits/spectrum.py). For each residual it squares the entire signed interval, including zero when necessary. It encloses every coefficient of the residual square using all four endpoints of the interval product. The cubic constant and physical residual cap use exact rational comparisons.
* [phase.cpp](phase.cpp) floors nonnegative exponents to thousandths before calling the previous upper table for $e^{-x}$. For signed matching losses the accumulator uses 64-bit signed arithmetic. At $|u|,|v|\le16$ each individual quadratic contribution has magnitude at most $301000\cdot2048$ and the fourth term at most $120\cdot32^4$. Multiplying their sum by $245\cdot3840$ remains below $2^{63}$. All six tables had a nonnegative minimum matching cost at every column. The negative-cost fallback uses the trivial fourth-power bound. The low-distance calculation counts blocks with any nonzero entry modulo eight. An earlier scratch calculation counted only odd entries. Correcting it changed 55 rows of the six-block input and 93 of the 56-block input. The final tables use the corrected calculation.
* [traces.cpp](traces.cpp) uses 64-bit signed sums for the second trace and 128-bit unsigned products and sums for the fourth trace. The bound $|K_{ij}|\le3840\cdot16^2$ on each output Gram entry gives $T\le256^2\cdot4(3840\cdot16^2)^2<2^{58}$ and $U\le T^2$. The [joint calculation](joint.py) uses exact integers, rounding lower distance roots down and upper roots up. For the mixed error, it floors the nonnegative exponent to $m$ thousandths and bounds $e^{-m/1000}$ by $(1+m/256000)^{-256}$ using eight upward-rounded squarings. All moment expenses and upper roots round up.
* [review_harmonic.py](review_harmonic.py) checks both sets of 6,656 prices at all later steps by the [independent rational tangents](../powers/review.py). It recomputes the cost sums, exact final rounding and the expanded sixth-degree polynomial at all saved inputs, at all three fitted roots and at, below and above the pole. It checks the agreement of the second traces with the previous moments on all columns. It directly recomputes two fourth traces without using period four. On one affected six-block pair it recomputes the full ordered lag sums, coherence and both low-distance bounds, including all seven nonzero frequencies. It checks cancellation patterns on four labels. These sampled cross-checks leave the remaining C++ kernels and the analysis of the experiment in the trust base.

## Research leads

The [IACR Graphify record](graph.json) preserves the queries, snapshot, claim identifiers and PDF hashes. The following pages were inspected in the local snapshot.

* [RoK and Roll](https://eprint.iacr.org/2025/1220) ([page 21](http://192.168.1.112:8765/v1/papers/2025/1220/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=21)) replaces a projection heuristic for a specified input distribution. We kept the actual input fixed and averaged only the randomness supplied by the proposal. Its projection distribution is different.
* [High-Precision Functional Bootstrapping for CKKS from Fourier Extension](https://eprint.iacr.org/2026/367) ([page 5](http://192.168.1.112:8765/v1/papers/2026/367/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5)) discusses how the regularity of a periodic extension affects its low-degree approximation. Here both finite parity grids are fully specified, so an exact residual can be carried along.
* [General Functional Bootstrapping using CKKS](https://eprint.iacr.org/2024/1623) ([page 22](http://192.168.1.112:8765/v1/papers/2024/1623/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=22)) illustrates how a cosine term can represent discrete values. This suggested isolating the first frequency and keeping its phase through products, with all other frequencies charged to a separate remainder.
* [Sparse Hermite Interpolation Method for Discrete-CKKS Functional Bootstrapping](https://eprint.iacr.org/2026/1026) ([page 35](http://192.168.1.112:8765/v1/papers/2026/1026/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=35)) discusses a real Chebyshev representation and numerical error. I tested polynomial upper bounds and used exact rational identities for the final price polynomial.

[Sharp approximations to the Bernoulli periodic functions by trigonometric polynomials](https://arxiv.org/pdf/0809.4049#page=1) also motivated a one-sided trigonometric approximation. An exploratory floating-point fit at degree two on all 256 residues raised the column center by roughly 2,960. The exact harmonic split avoids that cost. No estimate from these papers is used as a hypothesis.

The slope 125 and the three roots in the degree-six calculation are design choices tested on the archived examples. The comparison is in-sample. The [two-column criterion](pairs.md) and the [degree-six calculation](averaging.md#which-moments-would-suffice) are alternative ways to control the earlier average.
