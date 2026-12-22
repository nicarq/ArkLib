# Ten missing ranks on the original schedule

Fix any admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Leave all addresses, masks, stops, first successes, retries and the original direct [73,231-byte proof](../../refs/schedule-catalog.tsv#L94) unchanged. Write $H_3$ for reaching L3 and exhausting its 4,096 attempts. Let $\Delta=2048-r_+-r_-$ be the sum of the row deficits of the root digit matrix in the two large field factors, and $\delta_b$ the sum of the deficits on [the 128 labels](../residues/shifts.md) of response block b.

| Hypothesis | Response fee X | Image fee Y | Upper bound on $\Pr[H_3]$ |
|---|---:|---:|---:|
| $\Delta\le9$ | .000548724 | .000387439 | **.000958510** |
| $\Delta\le10,\ \delta_6,\delta_9\le9$ | .000548724 | .000570439 | **.001142430** |
| $\Delta\le10,\ \delta_6=10$ | .000805402 | .000642984 | **.001473307** |
| $\Delta\le10,\ \delta_9=10$ | .000805402 | .001422541 | **.002256782** |

Hence **.002256782** holds through ten missing ranks without a local test. The unrestricted probability remains open.

## Why the estimates hold

[The response calculation](rows.md) uses an average of eight projected dimensions, keeping the same set of rows for every residue class. On a row with two native equation units, only a label fixed by the row equations can be removed by projection. In the other case a partial label supplies 128 independent columns with fewer visible digit coordinates. We extend them to a basis. Every nonconstant pivot costs its full possible rank on those coordinates.

[The opening comparison](opening.md) retains one evaluation of the ordinary products when necessary. Removing 27 possible roots per coordinate from the point integral controls all one-variable factors in the opening sum. The estimate charges the discarded mass. The bias bound of $2^{-107}$ for block 15 and the separate loss $2^{-40}$ apply through ten missing ranks.

[The payments](price.md) allow arbitrary energies at two targets in each exceptional case. They use the other cells in the same columns with the designated energy ceiling. A lower-degree polynomial handles the weakest positive bias estimates. The [finite sampling comparison](../population/prices.md) gives
$$
 \Pr[H_3]\le2307\cdot10^{-9}+\frac{200}{199}(1/65536+X+Y).
$$
The table uses the unnormalized reached law.

## Checks

Run `bash pooledcost/check.sh --kernel` from the [research directory](../../README.md). The replay checks [row budgets](subset.py), [opening bounds](guarded.py) and [the four fees](payments.py). [OverlapRows](../pool/modules/OverlapRows.lean) checks the subset argument under the rank and aggregate budget hypotheses. [GuardPoint](../pool/modules/GuardPoint.lean) checks the root, restricted mean and dimension implications. [ReducedPrice](../pool/modules/ReducedPrice.lean) proves the polynomial comparison and the numerical conclusions under the fee and retry bounds. The application to the shared setup uses the written proofs and arithmetic checks.
