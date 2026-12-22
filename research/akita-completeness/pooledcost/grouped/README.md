# Three differences for correlated response rows

For any fixed admitted root and ordinary query with $\Delta\le15$, the probability of reaching L3 and exhausting its 4,096 attempts is at most **.000977248**. Here $\Delta=2048-r_+-r_-$ sums the two deficits on the root digit matrix. All placements are allowed. This uses the [shared ideal setup](../../historymass/README.md#experiment), unchanged [73,231-byte proof](../../refs/schedule-catalog.tsv#L94), masks, six radix-eight slots, points, selection rules and stops. The unrestricted .004 target remains open.

| Maximum $\Delta$ | Weight denominator | Image fee Y | Bound on $\Pr[H_3]$ |
|---:|---:|---:|---:|
| 9 | 789060356 | .000301715 | **.000872356** |
| 10 | 800660356 | .000312304 | **.000882998** |
| 11 | 810660356 | .000321701 | **.000892442** |
| 12 | 822260356 | .000333161 | **.000903960** |
| 13 | 835460356 | .000347210 | **.000918079** |
| 14 | 850260356 | .000365804 | **.000936767** |
| 15 | 878260356 | .000406083 | **.000977248** |

The [row calculation](rows.md) allows changes on different groups of residue classes while preserving just enough observations to remove their phases. It uses the [eight-corner digit count](corners.md). The [opening comparison](opening.md) counts the span of all eight ordinary product functionals, including any one retained evaluation. It gives a substitution loss below $2^{-40}$ through twenty missing ranks. That is a partial estimate on one step.

## Paying for the 300 images

Use the [first polynomial and its degree-four variant](../overlap/price.md#two-polynomials) with image coefficient .795, response coefficient .655 and center .600. Keep the [earlier 198 assignments](../bridge/comparison.md) and pay individually for the remaining 72 responses and the 30 later images. No target is omitted. The [finite sampling bound](../population/prices.md) gives
$$
 \Pr[H_3]\le2307/10^9+(200/199)(1/65536+X+Y)
$$
with [response fee](../population/choices.log) $X\le.000548724$ through $\Delta=19$. Use the following assignments for Y.

1. Order targets in each response block by decreasing intersection z. Use [group_ranks.py](group_ranks.py) or the earlier [affine comparison](../affine/rows.md) when stronger. These use the same extended image. For every response block and local deficit through fifteen, the first two exponents for a character active on both components are at least 53 and 84. Every later exponent is at least 143.
2. At exponents at least 143 and 14 for both components and one component respectively, use the direct test. If only the first holds, use the ordinary half test. Otherwise use the lower-degree quadratic on each half from [the previous payment](../overlap/price.md#paying-for-the-additional-positions) at the certified exponent capped at 85. A nonconstant character on that half is active on both components. For each special half test either of the two polynomials is valid. Use the cheaper price for the fixed class and exponent. All choices precede the tape.
3. For the later images use the exponents 96, 107 and 95 respectively for blocks 14, 15 and 29. Allow all exclusions in [the opening bounds](opening.md#opening-and-other-costs-through-fifteen) on clipped terms. Use $2^{-80}$ per image on the fifty B0 losses from blocks 6–9 and 29. All raw costs use the same earlier transport factor 1.000421 as in the previous payment.

## Maximizing over the locations of the missing rows

Use the [ordinary weights](../overlap/price.md#weights-and-profiles) before normalization. To every split add the same physical class increment. For special splits at exponent e add another 40 million units if $e<64$, 20 million if $64\le e<80$, or 10 million otherwise. Start from 779460356 and add the maximum sum of these ordinary and special increases to get the denominator k. Divide all weights by k.

Here is how [circle.py](circle.py) computes a maximum for either the weights or the prices. For a block b with local deficit j, count the splits among all ten targets, capped at the number of additional images in the block. Sum that many largest ordinary increases over physical classes in the block. For the special targets take the largest additional increase among classes present in b, separately per exponent. Counting the leading special targets suffices even in the blocks with four additional images because only the first two can require this payment. For each j take the maximum over deficits up to j.

Each label omitted from a field basis touches a singleton or two adjacent blocks. Enlarge singletons to adjacent pairs and pad to the deficit cap. If $x_b$ pairs occupy edge $(b,b+1\bmod12)$ then the lookup at $x_{b-1}+x_b$ bounds block b. To maximize the total fix $x_0$, then choose each following edge value from zero to the remaining budget. The final edge receives the remainder, paying the last block and the first. The computed maximum over $x_0$ covers all placements. The script checks this recurrence against enumeration on cycles of lengths three through six at caps through four.

For the prices use the same first five [earlier fees](../bridge/allowance.py), unused weight, unit payments and window allowances as in the [previous polynomial bound](../affine/price.md#weights-and-losses). Take the positive part of each ordinary split price above the corresponding unit payment, then the positive part of each special price above the unit plus this ordinary increase. The cycle maximum applies to their sum. Add the direct spectral costs for all 72 responses, the 30 later costs and the exclusions. Round up only after summing exact fractions. The [log](circle.log) reports the two base payments, split increases, two spectral allowances, exclusions, Y, X and the joint bound in billionths.

## What was checked

Run `bash pooledcost/check.sh --kernel` from the [research directory](../../README.md). The replay builds [corners.cpp](corners.cpp), checks [the digit laws](cube_law.py), [the ranks](group_ranks.py), [the opening charges](directions.py) and [the payments](circle.py). [CubeAverage](../pool/modules/CubeAverage.lean), [GroupedLoss](../pool/modules/GroupedLoss.lean), [OppositePairs](../pool/modules/OppositePairs.lean) and [MixedPowers](../pool/modules/MixedPowers.lean) check the averaging step, linear and combinatorial inequalities, cube identity and final budget implications with their stated hypotheses. The connection to the actual draws requires the written arguments and the finite calculations.
