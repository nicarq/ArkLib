# All the partial openings, including a zero early rank

Fix any admitted request and ordinary query before the [ideal shared setup and honest draws](../../historymass/README.md#experiment). Assume every native row is active and the total rank decrease on deleting the first 640 big columns is at most two across the two large fields. Retain the existing [73,231 bytes](../../refs/schedule-catalog.tsv#L94), all original thresholds, digit and address conventions, point and mask labels, stops, first successes and attempt counts.

Write $H_3$ for reaching L3 and exhausting its 4,096 attempts. Let $R_{10}$ be the actual sum of the ten [centered image scores](../bridge/README.md#what-to-measure) on block 29. We obtain
$$
 \Pr[H_3,\ R_{10}\le .038089]\le .004.
$$
This is an intersection. The result needs **no** condition on the early T1 rank d. In particular it includes every rank-one pair with all rows active, even when d vanishes. With a rank restriction the cutoffs are larger.

| Event on the selected L0 draw | Sufficient cutoff for the ten scores | Upper bound on the joint probability |
|---|---:|---:|
| All d | .038089 | .004 |
| $d\ge1024$ | .196203 | .004 |
| $d\ge2048$ | .279208 | .004 |

None of these cutoffs is an asserted tail estimate. For instance in the first row a bound on the full reached integral of $(R_{10}-.030)_+$ below .000032210 would also suffice for .004 by [the same line argument](../eightrows/means.md#integrating-the-line). The unrestricted probability remains open.

## Why rank zero is different

A positive rank supplies a short-list test on the raw T1 readouts. With rank zero, use the [actual opening row](exposure.md#zero-d) and the real dimension implied by a modular constraint on 4,096 digits. The [projection test](projection.md) sees at most sixteen times in any of its Fourier terms. At that sparsity a [single restriction](phase.md) ensures a nonconstant phase. For each fixed frequency the much stronger estimate uses three point variables and the [two-variable Kloosterman bound](https://web.math.princeton.edu/~nmk/Katz-GKM.pdf#page=28). A common coefficient bound then pays for exceptional frequencies without assuming independence from the chosen projection. The corresponding [linear digit spectrum](spectrum.md) uses all the actual field addresses.

## Cost and verification

Use [the previous group prices](../fullgroups/README.md#cost-on-the-retained-histories) of .072939685 on 230 positions and .083961038 on another 40. Keep two more billionths per unit of retained mass for all the exceptions in these and the new comparisons together. This includes the original charge on the nine positions of block 14. Its nine-target threshold and excess cost .002383013. The last position costs .010304690 by the individual projection test. [The remaining prices](price.md) cost at most .246507138 on block 15 uniformly across all d. At $d\ge1024$ use .088393189. At $d\ge2048$ use .005387923. The [arithmetic](opening_cases.log) uses original unrounded quantities and line 5 at scales .765 and .785. The permitted total is at least .454184779 using the [all-active response mean](../activity/README.md) .000919375.

[PointBands.lowProjection](../pool/modules/PointBands.lean) checks the addition of projected dimensions to the kernel under the specified support and independence hypotheses. [CubicPhase.shift, two and eliminate](../pool/modules/CubicPhase.lean) check the translation, surviving coefficients and slope equation when the cubic coefficient is nonzero. [PointTransfer.adaptive and common](../pool/modules/PointTransfer.lean) bound the chosen test using a common coefficient bound, raw frequency probabilities and a bound on a single weighted mean. `finish` checks the first row's arithmetic assuming the separate estimates. The physical identifications, digit counts, polynomial and character estimates including the external theorem, and grid calculations are outside these Lean lemmas.

Run `bash pooledcost/check.sh --kernel` at the research root to replay the numerical tables and the pool in a clean environment.
