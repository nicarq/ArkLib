# Four differences on the shared tape

For every fixed admitted root and ordinary query with $\Delta\le20$, the probability of reaching L3 and exhausting all 4,096 attempts is at most **.001128782**. Here $\Delta=2048-r_+-r_-$ adds the deficits of the two field ranks of the root digit matrix. No additional local restriction is needed. Use the [ideal shared setup](../../historymass/README.md#experiment), [73,231-byte direct proof](../../refs/schedule-catalog.tsv#L94) and original six radix-eight slots, addresses, masks, points, passage and retry rules. This estimate leaves the unrestricted .004 target open.

| Maximum $\Delta$ | Weight denominator | Image fee Y | Response fee X | Joint upper bound |
|---:|---:|---:|---:|---:|
| 9 | 779460356 | .000293190 | .000548724 | .000863788 |
| 10 | 782660356 | .000295944 | .000548724 | .000866556 |
| 11 | 785860356 | .000298744 | .000548724 | .000869370 |
| 12 | 785860356 | .000298744 | .000548724 | .000869370 |
| 13 | 787460356 | .000300241 | .000548724 | .000870874 |
| 14 | 789060356 | .000301733 | .000548724 | .000872374 |
| 15 | 799060356 | .000310462 | .000548724 | .000881146 |
| 16 | 810660356 | .000327018 | .000548724 | .000897786 |
| 17 | 830660356 | .000348231 | .000548724 | .000919105 |
| 18 | 833860356 | .000351216 | .000548724 | .000922105 |
| 19 | 862260356 | .000381807 | .000548724 | .000952850 |
| 20 | 873860356 | .000397835 | .000707748 | .001128782 |

## Where the extra room comes from

The [new row comparison](rows.md) partitions the other observations into two groups. Two changes of the setup preserve the first group and two preserve the second. This permits a larger space of variations for each change. [A finite digit calculation](words.md) after localization to small integer steps bounds the resulting fourth differences. Separately, taking the root before averaging the cosets improves the earlier three-difference calculation. The [opening payment](opening.md) replaces a factor for each erased digit by a single payment for the word.

## Joint pricing

Use the [previous payment for all 300 images](../grouped/README.md#paying-for-the-300-images) at image scale .795, response scale .655 and center .600. Take the earlier 198 assignments and charge all remaining 72 response positions and the 30 positions in blocks 14, 15 and 29. For the responses use [the new exponents](row_rates.log) for the direct, ordinary split and special split tests. Through twenty the two-component exponents are at least 54, 82 and 146 at the first three positions. Use the same two polynomials and cap the special exponents at 85. For the late charges and exceptions use [the new table](opening.md#other-substitution-costs).

[placement.py](placement.py) computes the maximum weight increases and price increases separately. For each block and local cap take the ordered list of positions needing a split, truncated to the number of additional positions in the block. An actual subset of the ten positions can use this list in order because the exponents are nondecreasing. For each slot assign any remaining physical class in the block, decrementing its multiplicity. Maximize the remaining payment recursively. This counts all distinct class assignments, including choices that the early assignment might preclude. Each split gets its ordinary class increment. At a special split add 40, 20 or 10 million units according as its exponent is below 64, from 64 to 79, or at least 80. With the resulting denominator fixed, repeat the maximization for the nonnegative part of the increase above the base unit price. Use the [same twelve-block cycle maximum](../grouped/README.md#maximizing-over-the-locations-of-the-missing-rows) for each sum, taking running maxima to allow local deficits below their caps.

For X use the two columns in [the existing response calculation](../population/choices.log) at .655. Through nineteen the first rate applies. At twenty take the larger allowance valid through 47. Use [the same reached probability inequality](../population/prices.md)
$$
 \Pr[H_3]\le2307/10^9+(200/199)(1/65536+X+Y).
$$
The [log](placement.log) gives each charge in billionths. The total Y is rounded upward once after summing rational charges.

## Verification

Run `bash pooledcost/check.sh --kernel` from the [research directory](../../README.md). The replay checks the digit counts, row rates, common costs, final fees and their logs. [FourthAverage](../pool/modules/FourthAverage.lean) checks the fourth difference and localization inequalities. [LocalStepBudget](../pool/modules/LocalStepBudget.lean) checks the dimension and rate combinations, the limiting row selection, the erasure inequality over the rationals and the last probability implication. The physical identifications and the numerical hypotheses still rely on the written argument and finite checks.
