# Eight missing ranks without a local test

Fix any admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Retain the same direct [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94), reused addresses, selection rules, stops, masks, points and six radix-eight response slots. Let $H_3$ be reaching L3 and exhausting its 4,096 attempts. Write $\Delta=2048-r_+-r_-$ for the sum of the two rank deficits of the [root digit matrix](../residues/shifts.md#observations-on-a-single-class). The following bounds apply to the original joint probability.

| Hypothesis | Response fee | Image fee | Upper bound on $\Pr[H_3]$ |
|---|---:|---:|---:|
| $\Delta\le7$ | .000548724 | .000311648 | **.000882338** |
| $\Delta\le8$ | .000548724 | .000333996 | **.000904799** |

No further local rank, column deletion or energy test enters either row. This covers all placements of the missing ranks through eight. The estimate for arbitrary $\Delta$ remains open.

## What changed

[One set of pivot words](rows.md) suffices in the translated response argument. The phase on an affine row is bounded using four evaluations at the corners of an additive parallelogram. Counting carries gives an estimate on the independent words after eliminating the pivots once. The [shifted ordinary products](boundary.md) also retain all 2,047 extra scalar observations in block 6. For that block, at deficit eight, the two weakest comparison exponents are 87 and 104. Both suffice for the special price requiring 85. The other 118 response comparisons have exponent at least 143 on characters active in both components.

The [price calculation](price.md) covers all 300 images. It uses a polynomial for the scaled argument of the image fee. In particular the scale applies to the constant part of the image score as well as its fluctuations. The other term uses the [scaled response estimate](../population/choices.log) at the same reached history. If X and Y denote these two fees, the [finite sampling comparison](../population/prices.md) gives
$$
 \Pr[H_3]\le2307\cdot10^{-9}+\frac{200}{199}(1/65536+X+Y).
$$
All earlier losses in the image and response estimates are included in X and Y. The separate 2,307 billionths cover the designated row and fixed words.

## Checks and source

[AffineMaskRows](../pool/modules/AffineMaskRows.lean), [BoundaryShift](../pool/modules/BoundaryShift.lean) and [AffineMaskBudget](../pool/modules/AffineMaskBudget.lean) check the indicated conditional inequalities, dimension argument and tight integer budget. [ScaledLine.support, seven and eight](../pool/modules/ScaledLine.lean) check the price reduction and the numerical implications under their hypotheses. The correspondence to the physical experiment, analytic application and finite arithmetic rely on written arguments and executable checks. Run `bash pooledcost/check.sh --kernel` from the [research root](../../README.md). The replay includes the exact [carry counts](wraps.py), [row capacities](capacities.py), [boundary shifts](edge_shift.py), [independent checks](exhaustive.py) and [final table](tariff.py).

An IACR Graphify search for projections of affine sources and concentration on snapshot `42e3510924888a4a21dbb5a8d8c09db639c15328f832146ea597e8d5511f19a2` led to [Tight Constants in Talagrand's Boolean Convolution Inequality](https://eprint.iacr.org/2026/2032), page 39, Lemma 5.3. Its separation of fixed data from a combinatorial count suggested conditioning before counting the carry patterns. The independent mixtures and separation gap in that lemma are absent here. The proof uses no numerical estimate from the paper.
