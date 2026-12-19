# When all twelve blocks lack both projection and cancellation

**The event can happen on every reach for an honest input.** The zero witness gives no free projection in any block and no cancellation of the joint phase. Its responses also vanish, so all six L3 energy tests pass. The [deterministic energy check](budget.md#a-deterministic-alternative-before-l2-selection) removes these histories before estimating how often the tests fail.

For the [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) the proof stays at **73,231 bytes**. All results concern a fixed admitted root and ordinary query chosen before the ideal shared setup in the [original experiment](../historymass/README.md#experiment). No extra randomness, retry, verifier check or proof field is required. The general completeness claim remains open.

## What is bounded

| Scope | Result |
|---|---|
| [Fixed-root dimension test](windows.md) | If the ranks in the two field factors sum to at least 1,896 out of 2,048, the probability of reaching L2 with any missing projection among the tested terms is below $2^{-2033}$. The [actual pair geometry](pairs.md#seventy-tests-on-the-initial-draw) lowers the sufficient rank to **1,895** for the nonconstant products. Local conditions can work at much lower rank. |
| [One family of rank three](windows.md#a-rank-three-family) | A four-coordinate ternary code separates any needed offset from the other three. This permits repeated images and zero tail rank. For this family the same exception is below $2^{-28657}$. |
| [Several partially free blocks](profile.md#a-joint-bound-with-arbitrary-dependence) | For any fixed term, reaching a qualifying partial-rank pattern yet exceeding the exact cancellation allowance has probability below $2^{-21}$. Twelve singleton blocks of order 16 can each lack 28 of 128 words. No independence between their projections is used. |
| [Inexpensive loss test](profile.md#an-independent-bound-on-the-inexpensive-direct-test) | With the stated order-16 profile in twelve blocks, reaching that profile and having total loss below 24 costs at most 473 parts per billion per fixed term. This covers the single-plane singleton case with 35 missing words per block. |
| [Aggregate cost](budget.md#applying-the-two-projection-estimates) | Summing the partial-rank estimates with their actual coefficient budgets adds less than $6\cdot10^{-11}$ to the normalized price. The common fixed-root exception adds less than $2^{-2010}$. These are integrated costs. |
| [Any remaining pair](pairs.md) | On an eligible history the two absolute covariances for a pair sum to at most .894. Charge a whole pair at that cap if the termwise sum is larger. Testing a stronger sufficient rank condition on all 130,816 unordered pairs requires just **70 classes** before the setup is observed. |

The per-term probabilities are joint masses with the stated hypotheses. They give neither a bound conditional on achieving a profile nor a simultaneous bound over all terms. Only the first two rows use a simultaneous exception. [Written proofs](budget.md) give the exact events and explain how to average them.

## Outstanding probability

Let $B$ denote the probability of reaching L3 with no positive label from the six sufficient tests. The [revised estimate](budget.md#applying-the-two-projection-estimates) gives $B<.004$ if the following three conditions hold.

1. At most .0004 reached mass misses both the deterministic alternative and earlier eligibility.
2. The capped charge for unresolved low products is at most 1.1599 ppm.
3. The signed leading-square integral on the eligible histories still being charged is nonpositive after the 206 ppm allowance.

For the second condition one sufficient goal is to bound the [expected fraction of flagged pairs](pairs.md#two-sufficient-probabilities) by 197 parts per billion on a single initial draw. This test can overcount badly on dependent roots. A more selective route keeps the actual local ranks and cancellation and checks how often many unresolved pairs survive **together** with eligibility and large energy. No bound on that frequency is established for every root. The [remaining L4 energy](../historymass/README.md#what-remains) is a separate question even if all three conditions hold.

## Verification

Run `bash blockcover/replay.sh --local` from the private research directory. Without `--local` it continues into the previous research chain. The script uses Lean 4.36, the ArkLib Mathlib packages, Python and the native fixture harness.

* [28 Lean lemmas](BlockCover.lean) and [axiom report](axioms.log) cover the dimension inequalities, pivot and kernel counts, ternary isolation, product averaging, digit bounds, variance cap and numerical implications. The probability proof and correspondence with the full protocol include written reasoning.
* [Layout checks](windows.log) and [independent controls](controls.log) cover the 837 marked subsets, 32,768 small overlapping matrices, 189 small negacyclic maps, six fourth moments on all 256 grids each, 29,761 raw scalars and all 512 column positions.
* [Native reconstruction](native.sh) adjusts the fixture reader's 56-entry count in a scratch copy for the 99-entry and empty examples. [Results](native.log) check 4,224 packed cells, eight nine-row ranks and the zero history. The examples check the model and indexing. They do not estimate any rejection probability.
* [Moment prices](profile.py) use rational upper bounds. [Pair enumeration](pairs.py) checks physical and symbolic layouts and the two sufficient probability thresholds.

## IACR Search and Graphify

Twelve searches of the 12,001-paper snapshot produced the [three selected records](graph.json). I checked the indexed claims and PDF hashes. The following ideas informed the argument. The numerical bounds here were derived for this specific sampler and layout.

* [On Unbounded Cover-Free Families: Generalizations, New Constructions, Bounds, Implementations and Applications](https://eprint.iacr.org/2026/3225), [indexed page 23](http://192.168.1.112:8765/v1/papers/2026/3225/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=23) and [construction 1 on page 5](http://192.168.1.112:8765/v1/papers/2026/3225/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=5). The polynomial construction suggested using three evaluations of affine functions over the ternary field. Adding the slope as a fourth coordinate separates a mark from three other offsets. The window shifts enforce consistency at a shared physical row.
* [Optimal Proximity Gaps for Subspace-Design Codes and (Random) Reed-Solomon Codes](https://eprint.iacr.org/2025/2054), [indexed page 20](http://192.168.1.112:8765/v1/papers/2025/2054/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=20). Lemma 4.1 motivated counting local dimension losses over overlapping sets. The proof here uses the actual rank increments and does not require the witness to be a subspace-design code.
* [Multi-Instance Randomness Extraction and Security against Bounded-Storage Mass Surveillance](https://eprint.iacr.org/2023/409), [indexed page 5](http://192.168.1.112:8765/v1/papers/2023/409/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=5). The distinction between individual deterministic sources and randomness spread across several sources motivated the partial projection test. We average the actual mask moments directly. There are no independent extractor seeds in this setup.
