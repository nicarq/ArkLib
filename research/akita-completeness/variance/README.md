# L3 retry bounds with part of the shared setup still random

For 13 saved observations, we can now average over the setup entries that determine **111 to 215 of the 300 inner images**. The largest conditional upper bound is **0.9106%** for reaching L3 and exhausting all 4,096 coefficient attempts there. The [schedule](../refs/schedule-catalog.tsv#L94) remains at **73,231 bytes**. The argument changes how we analyze the prover. All draws, messages, checks, caps and retry budgets stay the same.

Fix the root and ordinary query before the ideal setup and coins. Each observation keeps the earlier data that determine the L2 input, the visible images and the applicable exposure rule. It leaves some shared setup coordinates uniform. The [previous 0.8925% maximum](../harmonics/README.md) fixed all images. These maxima describe different conditioning and different price choices. The cases come from a shared reference tape. Their frequencies give no estimate of the probability of any earlier observation.

## How much randomness suffices

A [two-coordinate change of basis](projection.md) leaves just two uniform ring elements per active setup output row. In the field example, twelve ring elements suffice for the moments of the charges for 180 images. Those images cannot all be independent. We work with groups of eight digit columns, keep dependence inside each group and check every pair of images in a common setup row in both CRT fields. Each pair of groups has the required joint law. This is enough for variances of sums. These coordinates already exist in the setup.

The [general argument](projection.md#existence-when-the-explicit-weights-fail) preserves any available individual and pair ranks under the stated disjoint-row exposure. It does not supply a free direction where none exists. A dependent pair can still be charged using Cauchy–Schwarz. For the saved inputs, all 20,032 pair checks passed both before and after projection.

## Conditional results

Here $A$ is the sum of fixed column prices and $B$ is the sum of bounds on the expected penalties in the [retry inequality](argument.md#probability-space). Standard deviations are in billions of price units. Intervals round outwards. The last column rounds up to one part per million. Each bound averages over the remaining setup directions, the L2 nonce search, the shared opening point and the L3 attempts.

| Input | Images averaged | Hidden ring elements | Same-row pairs | sd of $A$ | Upper sd of $B$ | L3 joint upper bound |
|---|---:|---:|---:|---:|---:|---:|
| signed | 142 | 20 | 986 | 0.198–0.199 | 0.0071 | 0.2714% |
| dense | 154 | 18 | 1265 | 0.920–0.924 | 0.0111 | 0.6347% |
| single | 111 | 20 | 583 | 0.988–0.991 | 0.0037 | 0.1402% |
| left | 119 | 18 | 747 | 1.060–1.064 | 0.0050 | 0.2100% |
| right | 116 | 20 | 658 | 1.300–1.304 | 0.0038 | 0.1682% |
| zero | 125 | 20 | 734 | 0.095–0.097 | 0.0043 | 0.1547% |
| scatter6 | 215 | 18 | 2589 | 2.025–2.032 | 0.0099 | 0.8842% |
| scatter56 | 206 | 14 | 2935 | 2.005–2.011 | 0.0067 | 0.8222% |
| constant | 180 | 12 | 2610 | 1.904–1.910 | 0.0065 | 0.8987% |
| alternating | 180 | 12 | 2610 | 1.908–1.914 | 0.0064 | 0.8909% |
| field | 180 | 12 | 2610 | 1.917–1.923 | 0.0064 | 0.9106% |
| scatterRankOne | 135 | 18 | 985 | 0.550–0.553 | 0.0130 | 0.7213% |
| scatterEdge | 122 | 20 | 720 | 0.949–0.953 | 0.0059 | 0.1781% |

See [conditional means and variances](results.tsv), [standard deviations](spread.tsv), [directions](project.tsv), [setup perturbations](changes.tsv) and [reproduction and sources](checks.md).

## Why the variance estimate changed

The [earlier sufficient test](../harmonics/pairs.md) allotted 1.25 billion units to the standard deviation of $A$. With the price choices here the lower bound already exceeds that amount on six observations, even before mixing over earlier histories. The lower bounds apply only to this rule and these conditional laws. They do not rule out the earlier test under its own policy or under another distribution.

The [new inequality](argument.md#allowing-the-penalty-to-vary) also uses the variance of $B$. It tolerates an $A$ standard deviation of 4 billion when $B$ has standard deviation at most 0.2 billion and the two mean bounds hold. All 13 cases individually meet those conditions. The 1% target is a diagnostic for this event.

## Remaining proof

For an arbitrary root, the missing step is to control how the conditional means vary with the earlier honest folds, along with the average conditional variances. The [remaining conditions](argument.md#what-remains-over-earlier-prefixes) give an explicit budget for that step. They include histories with few free directions and must account for earlier nonce selection. A bound for this joint L3 event alone would still leave L4 and the other stopping conditions open.
