# Universal admission through L2

**Eliminated hypotheses**. [Stock.early_exceptional](EarlyStock.lean) discharges the three inequalities for h=0,1,2 formerly required by the stage estimates. In [StockBudget](StockBudget.lean) and [TierBudget](TierBudget.lean) the only remaining field for the first four levels is `third`, at h=3.

For every coefficient table f, query r, shared tape and complete table of draws ω, [Stock.early_score](EarlyStock.lean) bounds `score f r h ω` below by one minus the following numbers. On an unreached level the score is one. On any reached level it is the probability of passing with a fresh attempt at that exact source. These are one-attempt failure bounds.

| Level | Bound | Input to the estimate |
|---|---:|---|
| L0 | 0.003279282600 | Every native digit is in [−64,63]. |
| L1 | 0.000000001500 | Every digit from the root fold is in [−4,3]. |
| L2 | 0.0047198061 | The packed source comes from digits in [−8,7]. |

Consequently the mass of admission below 1/40 vanishes at each of these levels. The [retry identity](First.lean) and [exceptional bound](Exceptional.lean) allow the usual 2⁻¹⁴⁹ bound on exhaustion. No assumption about rank, setup independence between folds, or the distribution of the previous winning nonce is needed. Later estimates must still use the distribution induced by those first successes.

## Correspondence with the unchanged sampler

* [The digit bounds](EarlyCells.lean) follow directly from balanced decomposition, including the high digits and zero padding. [The fold identities](EarlyFold.lean) express the actual negacyclic response and pass predicate on the finite row and column grid. [The packing identity](EarlyPack.lean) maps the L2 grid back to the previous digits.
* [The colex proof](EarlyColex.lean) identifies the recursive unranking and the order of the signs. [The root argument](EarlyRoot.lean) keeps the actual 87-bit support prefix, the complement used for the second support, and the 41 sign bits. Its moment bound is uniform in the two supports. [The root admission proof](EarlyNative.lean) applies this to the 1,024 independent rows of a prospective attempt.
* [L1 and L2](EarlyAdmission.lean) use the actual 129-bit mask words. The checker imports [EarlyRows](../offset/lean-plan/EarlyRows.lean) for the finite moment bounds and the L1 estimate. At L2 [the two tails](EarlyTail.lean) apply `EarlyRows.zm_mgf` to the unshifted sum. The successful interval is [−2184,1911]. The positive and negative cutoffs are 1912 and 2185, with tilts 9/500 and 103/5000. A kernel-checked rational calculation adds both tail bounds across the 131,072 coordinates. No offset or independent replacement tape enters the source.

[The end-to-end proof](EarlyStock.lean) obtains the needed source facts by inverting `reached`. It leaves the [frozen challenge](Challenge.lean) intact. The later levels have additional range, energy or pooling obligations. The conclusion here supplies no bound for those levels.
