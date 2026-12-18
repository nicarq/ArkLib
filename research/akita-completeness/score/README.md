# Moving the L3 test before the L2 nonce search

The proof stays at **73,231 bytes** on the [direct fp32 schedule](../refs/schedule-catalog.tsv#L94). This is an analysis of honest executions under the ideal shared setup. No message, challenge, cap, verification step or retry limit changes.

## What changed

For **every fixed admitted root and ordinary query**, the [new bound](argument.md#results) reduces L3 exhaustion to one event measurable before L2 nonce selection. Let $I$ mean reaching that search, $J$ reaching L3 and $H$ exhausting its 4,096 proposals. Define $B$ by the [126-image test](argument.md#a-test-using-fewer-actual-images) with the [extra charge for exceptional columns](exceptions.md#pay-for-the-excess) at 490 billion price units. It reads the remaining 174 images. Let $A_0$ mean that the previous conditional calculation already gives at most 0.9% at this prefix. Then
$$
 \Pr[J\land H]\le \Pr[I\land\neg B\land\neg A_0]+0.009546 .
$$
This inequality leaves no unknown term involving the selected L2 response or the shared opening point. The remaining prefix probability includes earlier folds and the shared setup. It is **unknown**. For a 1% diagnostic it would suffice to bound that joint mass by 454 per million.

For the [spanning class](../response/prices.md#the-spanning-class), let $B'$ use the 296-image test with the same extra charge at 470 billion units. It needs only four actual images. The variant using this test alone gives
$$
 \Pr[J\land H]\le \Pr[I\land\neg B']+0.007960 .
$$
This leaves 2,040 per million for prefix exceptions at the same diagnostic. There is also a [version admitting the earlier conditional test](argument.md#retaining-a-previous-conditional-bound). These statements have different hypotheses and different remaining events from the [earlier two-per-million calculation](../response/prices.md#the-spanning-class), which still needs the selected response.

Three ingredients made the change possible.

1. The [low cubic term](digits.md#the-cubic-cross-term) uses the joint signs of the low and middle planes. A calculation modulo four bounds the nonconstant terms even when rows coincide.
2. The [third moment of the common opening](digits.md#the-sign-of-the-opening-correction) has a useful sign for all 3,200 nonempty projection counts. This reduces the fourth moment used at the first 240 columns.
3. A [convex upper bound](argument.md#a-test-using-fewer-actual-images) separates image blocks after averaging the response. Each part uses its own uniform or zero comparison. No independence between blocks is required.

## Fixed-prefix comparison

The [three roots](../response/README.md#reconstructed-examples) use one saved tape. The last two have repeated T1 observations that invalidate an earlier rank test. These numbers upper-bound reaching L3 and exhausting the attempts **conditional on the particular prefix before the L2 search**. They integrate the L2 proposal, first passing selection, shared point and L3 attempts. They are not measurements of how often the prefix occurs.

| Root | Earlier harmonic calculation | New direct bound | Largest 126-image score over all placements, billions | 296-image score, billions |
|---|---:|---:|---:|---:|
| Separate | 0.8753% | 0.7536% | 473.455 | 465.652 |
| Rank two | 0.8748% | 0.7530% | 474.111 | 464.877 |
| Rank one | 0.8577% | 0.7346% | 469.009 | 465.875 |

The displayed values round upward. [The replay](examples.py) uses the same input, images and opening charges for both calculations. It maximizes the 126-image score over every subset of the requisite size in each block as a stress test. The probabilistic proof requires the earlier local selection. The [three prefixes](examples.log) were used when setting the limits, so they are development examples. The [thirteen earlier ratios](../harmonics/results.tsv) all satisfy $A_0$.

The [extension for exceptional columns](exceptions.md#three-earlier-prefixes) covers three earlier histories that miss 65, 111 and 173 of the simultaneous column tests. The new conditional bounds there are 0.7262%, 0.7500% and 0.7574%. Across both groups of three fixed examples the largest conditional upper bound falls from 0.8925% to 0.7574%.

## Verification

Run the following from the local research archive with Lean 4.36.0, ArkLib's populated Mathlib cache, Python 3 and a C++17 compiler.

~~~sh
bash score/replay.sh
bash score/flexible.sh
~~~

The replay reconstructs the three roots and all 2,400 image cell energies for each one. It checks the three final-block totals against the [previous reconstruction](../response/history.log). It regenerates the rotation, parity, harmonic, triple, opening, trace and spectral data and compares digests. The [price controls](controls.log) check the rounded one-cell prices by a separate convex hull. The 296-image alternative with a 490-billion budget gives 1.0510% before prefix failures, a negative control for the 1% diagnostic.

The [19 supporting Lean results](Prefix.lean) include the scalar moment comparisons, conversion to separate block expectations and the alternative bound. The [axiom report](axioms.log) contains only standard Lean axioms. The probability argument, linkage to the protocol and exhaustive calculations are documented mathematics and executable checks. A complete Lean theorem from the protocol definitions remains open. No independent model review was performed.

## Graphify evidence

Eight queries produced [seven saved pages from six papers](graph.json), with PDF hashes matched to the private IACR snapshot. The arguments here use those papers for ideas. The numerical bounds are specific to this experiment.

* [LEASH, Proposition 4.4](https://eprint.iacr.org/2026/2898), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). Its conditional treatment of the filtered challenges motivated keeping the actual dependent coefficient law. The [centered decomposition on page 14](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=14) is a separate example of using deterministic digit constraints.
* [A Critique on Average-Case Noise Analysis in RLWE-Based Homomorphic Encryption](https://eprint.iacr.org/2025/1036), [indexed page 4](http://192.168.1.112:8765/v1/papers/2025/1036/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4). Its discussion of the independence heuristic motivated checking the mixed terms before taking a norm bound.
* [Weight of Polynomial Products](https://eprint.iacr.org/2025/2180), [indexed page 3](http://192.168.1.112:8765/v1/papers/2025/2180/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3). The distinction between fixed-weight and independent laws motivated keeping the fixed-size support calculation in the response and using product measures only within the proven image comparison.
* [Akita](https://eprint.iacr.org/2026/1983), [indexed page 170](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=170). The packing constraints determine the column layout. All adjustable prices are internal to the analysis.

## Weighted assessment

I estimate **77/100**, up from [75/100](../response/README.md#weighted-assessment). The recursive distribution rises from 16 to 17 out of 25 for the cubic and opening bounds. Rejection accounting rises from 6 to 7 out of 15 for integrating the later response and reducing the unknown to a single earlier event. The other judgments remain 8/10 for the target, 14/15 for one fold, 29/30 for shared setup and 2/5 for end-to-end verification. This is an estimate of the work remaining. It has no probabilistic interpretation.

The next step is to bound the frequency and cost of exceptional columns across earlier folds. The [local eighth-moment targets](exceptions.md#explicit-sufficient-estimates-on-earlier-folds) separate the retained images from the column costs. Their estimates and the extension through L4 remain open.
