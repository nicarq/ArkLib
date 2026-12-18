# L3 exhaustion from two rotation tests

The [direct fp32 proof](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. All changes are to the honest-completeness analysis. The parameter choices, setup, transcript, attempt limits and verifier are unchanged.

## What the bound says

Fix the admitted root and ordinary query before the ideal setup and proposal draws. On the [300-image classes](../unseen/argument.md#claim-and-scope), let $I$ mean reaching the L2 search, $J$ reaching L3 and $H$ exhausting its 4,096 coefficient attempts. The [calculation](cost.md) gives
$$
 \Pr[J\land H]\le 0.008815+
 \Pr\!\left[I\land\left\{
 \max_r T(r)>58\,701\,704\,127\,368
 \ \text{or}\ \min_r C_{\min}(r)<8.3
 \right\}\right].
$$
Both statistics are computed directly on the same 512 pairs of physical cells in $S_2$, before L2 selection. The trace $T$ controls how large the raw response can be. The signed minimum $C_{\min}$ controls correlations between rotations that would prevent middle digits from spreading out. There is no remaining test on actual T2 images, low moments or opening ranks in this row of the result. For the 1% L3 diagnostic the remaining joint event must cost at most **1,185 parts per million**. Its probability is open.

The classes are periodic inputs with the specified ranks and four active anchors, the repeated-band example, and the two-type example with $E_0=0$. The [opening conditions](openings.md) hold in these cases by the residue coverage and boundary checks. They also meet the [mixed moment conditions](../characters/rows.md#experiment-and-sufficient-conditions). The [dense rank-56 example](../characters/rows.md#a-dense-rank-56-family-member) uses the 296-image row instead. Its allowance is 0.009004 plus the probability of reaching L2 with either test failing **or** the price statistic using four actual images over 500 billion. The new 126-image row also requires the opening and mixed moment conditions. The [previous general estimate](../characters/cost.md#combining-both-bounds-for-an-arbitrary-fixed-root) remains available outside them.

## How the tests replace the earlier estimates

* [Opening projections](openings.md). Each monomial through the fourth moment needs at most four coordinates. At a fixed setup count support choices by the kernel size of a binary map. This allows arbitrary setup-dependent offsets. Six slots of a single active image in each response block suffice. For three other blocks pay the full 24 cell maxima, keeping the law of the shared opening point intact.
* [Middle digits](modes.md). A signed pair lower bound controls the first three frequencies. Higher frequencies can coincide at some packed coefficients. Count how often each digit is used, keep the exact joint law at repeated pairs, and apply Hölder one digit at a time. The resulting additional probability across all 512 columns is below 0.164 parts per million.
* [High digits and L3 attempts](cost.md). The trace controls the raw center and both required moments. New prices allow the larger center and frequency bounds while paying for first-passing selection. Compared with the [earlier calculation](../characters/cost.md), the extra allowance has increased from 0.004214 to 0.008815 on the 300-image classes. The remaining event is simpler. Comparing the two constants alone gives no ordering of the total bounds.

## Checks and limitations

From the archive root run **bash shortspan/replay.sh** for Lean and arithmetic, and **bash shortspan/replay-cases.sh** for full source regeneration. The [15 supporting Lean lemmas](ShortSpan.lean) passed with [standard axioms](axioms.log). They cover finite fibers, the small-minor step, fourth powers, signed costs, trace bounds and scalar probability implications. The full probability argument is a written proof with finite checks. It has no end-to-end Lean theorem.

* [Opening counts](openings.log) include reduced dimensions and a five-slot control that misses the target. [Frequency checks](mode_bounds.log) use outward rounding. [Additional controls](controls.log) cover all rotation offsets, shared inputs at frequency 64, a failed pointwise estimate and tape-dependent offsets.
* [The price calculation](allowances.log) checks 11,121,291 integer inequalities. The 296-image allowance exceeds 1% at a 515 billion budget.
* [The new implementation](pairs.cpp) matched the earlier trace and harmonic calculations at all 3,584 pairs in [seven reconstructions](cases.log). The largest trace was 14,916,492,286,880 and the smallest signed cost was 9.2222624852. Four retained-price checks were all below 500 billion. These inputs share a reference tape. They test the arithmetic and layout. They cannot estimate the unknown joint probability or certify 300-image eligibility for every input.

## IACR Graphify

Eight queries led to [seven passages](graph.json). The seven downloaded PDF hashes match the indexed snapshot. The page links below identify the local indexed copies. The papers informed the proof choices. All placement counts and numeric bounds are specific to this calculation.

* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 17](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=17). The use of a basis for a small collection of inputs suggested comparing one projection per monomial.
* [Locally Computable High Independence Hashing](https://eprint.iacr.org/2026/622), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/622/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9). The limited-independence concentration argument suggested checking exactly which coordinates a moment uses.
* [Exact weight enumerators of binary linear codes in polynomial space](https://eprint.iacr.org/2026/3216), [indexed page 2](http://192.168.1.112:8765/v1/papers/2026/3216/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=2). Counting fixed-weight solutions at a given syndrome suggested bounding admissible supports by the whole affine fiber.
* [An Algebraic Approach to Circulant Column Parity Mixers](https://eprint.iacr.org/2023/1124), [indexed page 3](http://192.168.1.112:8765/v1/papers/2023/1124/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3). The discussion of local circulant rings suggested measuring the order at one for the binary shift map.
* [Weakly Super-Invertible Matrices and Constant Communication Dishonest Majority MPC](https://eprint.iacr.org/2024/503), [indexed page 41](http://192.168.1.112:8765/v1/papers/2024/503/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=41). The count of sparse null vectors suggested counting only short column relations, including every allowed input within paired groups.
* [Hachi: Efficient Lattice-Based Multilinear Polynomial Commitments over Extension Fields](https://eprint.iacr.org/2026/156), [indexed page 21](http://192.168.1.112:8765/v1/papers/2026/156/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=21). The equality function used for batching provided a reference for the common extension-field point. The joint law here is derived for Akita.
* [Local Leakage Resilience of Shamir Secret Sharing: Below Half Threshold Rate](https://eprint.iacr.org/2026/2454), [indexed page 25](http://192.168.1.112:8765/v1/papers/2026/2454/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=25). The product estimate by iterated Cauchy–Schwarz motivated applying Hölder along individual digits with bounded multiplicity.

## Weighted assessment

I estimate **84/100** against the [previous 82/100](../characters/README.md#weighted-assessment). Recursive distribution moves from 20 to 21 out of 25 for the opening and high-frequency probability bounds. Rejection moves from 9 to 10 out of 15 for reducing the remaining test to two statistics on the covered classes. The other scores stay at 8/10 for the target, 14/15 for one fold, 29/30 for shared setup and 2/5 for end-to-end verification. These weights estimate the work left. They do not predict the chance of success.

The next task is to bound the probability of **at least one failed test** under the earlier accepted draws. For sparse inputs whose rotations provide too little mixing, a direct energy estimate may be necessary. The arbitrary-root extension, propagation through L4 and the final completeness proof remain open.
