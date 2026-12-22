# Four missing ranks without a local test

Take any fixed admitted request and ordinary query in the [honest experiment](../../historymass/README.md#experiment). Use the original setup with repeated addresses, honest masks, early stops, selections, 4,096 attempts, six base-eight root slots and the same [73,231 bytes](../../refs/schedule-catalog.tsv#L94). Write $\Delta=2048-r_+-r_-$ for the sum of the two row deficits of the root digit matrix M over the two large field factors. Let $\delta_b$ be the corresponding sum from 128 on the labels touching response block b. Let $H_3$ denote reaching L3 and exhausting the attempts there.

| Hypotheses | X | Y | Upper bound on $\Pr[H_3]$ |
|---|---:|---:|---:|
| $\Delta\le2$ | 0.001060207 | 0.002346694 | 0.003439358 |
| $\Delta\le3$ | 0.001060207 | 0.002365610 | 0.003458369 |
| $\Delta\le4$ | 0.001060207 | 0.002611042 | **0.003705034** |
| $\Delta\le5$ and $\delta_6\le4$ | 0.001060207 | 0.002623703 | **0.003717759** |

No column deletion hypothesis enters any row. The [earlier calculation](../box/README.md) gives 0.003386435 at $\Delta=0$. The unrestricted estimate remains open.

## Why the location of the missing data helps

The old [response comparison](../residues/translation.md) drops up to $2(1024\delta_b+d)$ individual words from one of eight residue classes to absorb affine constraints. The [two bases](labels.md) allow the first $2048\delta_b$ deletions to be covered by $8\delta_b$ whole labels, common to all classes. The [projection argument](projections.md) uses this location information before choosing a class. Within one fixed block, the contribution from a label is confined to one interval of at most eleven slots in an S1 row. The different starts limit how much rank can be lost, even when the same columns carry large contributions in many rows.

Use the [same comparison on the actual raw inputs](../shifted/README.md#improvements-used) through $\Delta=5$, including the B0 substitutions, the full opening estimates for blocks 14 and 15 and the restricted estimate for block 29. Replace only the response image exponents and prices as follows. All bounds apply to one fixed target and one fixed character at a time, without imposing passage on the translated law. The price comparisons are on nonnegative tests with first-success transport.

## Assigning costs

Keep the [198 positions and five classes](../bridge/README.md#what-to-measure), the other 102 individual positions and the [two half tests](../deficit/README.md#two-half-tests-on-a-single-image). For each of the twelve response blocks order its ten targets by decreasing intersection dimension z as in [the second estimate](projections.md#a-second-estimate-for-a-small-intersection). This order depends only on the root.

* An ordinary image needs bias exponents 143 with both components active and 14 with one. If the one-component bound is insufficient, split into two halves. Only the two-component exponent then matters.
* For block 6 at $\delta_6=4$, the first two targets can use the special price below with two-component exponent 85. All later targets have exponent at least 143. Everywhere else the exponent 143 holds without an order restriction under the displayed hypotheses.
* [The count](widths.log) of targets needing any split, including special ones, is at most $0,2,2,3,6$ in block 6 for respective local deficits zero through four. The maxima in blocks 8 and 9 at local deficit five are two and three. The [width check](widths.py) uses $\lfloor32768/(m+1)\rfloor$ as the upper z after m targets. For each additional price take only targets outside the earlier assignments.

Use the [24 omission patterns](../deficit/README.md#which-response-images-to-split) with repetitions through the global cap, capping the number assigned to block 6 at four. The counts above are nondecreasing, so this allows every placement needed by the actual local deficits. The script takes the worst allowed placements separately for the weight and for the increase in price. It need not know which target indices have the largest intersections.

## A lower-degree price for two targets

Take $x=(E-4816)/400$. In physical classes 1, 2 and 3, the only classes in block 6, use the following convex quadratics in place of the [usual half quartic](../bridge/comparison.md#the-tests).

| Class | $10^6$ times the quadratic |
|---|---|
| 1 | $453700+178175x+103603x^2$ |
| 2 | $444890+221801x+189091x^2$ |
| 3 | $425699+215154x+187886x^2$ |

[The script](widths.py) checks domination of $b_i(E)$ at every integer from 0 to 14,336. Thus the average of the quadratic values at the two doubled half energies bounds the price on the whole plane. As before, subtract the same reference $\nu_i$. With v the centered sum on one doubled half over all eight planes, divided by $512m_i$, charge $(w/2)P(20v/w)$ for that half. Use the same $u=1$, $a=.600$ polynomial P and the full image weight w in the argument. The charge is nonnegative by the [supporting-line comparison](../bridge/comparison.md#one-supporting-line-for-the-full-sum).

Take the signed grid moments of the quadratic through order six on the half histogram, then combine eight independent planes on the reference grid. The two charges together have transport bound
$$
 1.000421\left(\rho_{128}\,w\mathbb E_{\rm grid}P(20v/w)+2^{-85}N\right).
$$
Indeed every nonzero character on a half is active on both components. Use the same [absolute Fourier norm bound](../deficit/README.md#two-half-tests-on-a-single-image) with the centered quadratic coefficients. The total N across both halves is at most $2^{70}$ for the weights used here. The calculation uses the two marginal laws separately throughout.

## Adding the charges

Use the [shifted price assembly](../shifted/README.md#prices) with ordinary split increments $10^5(32,15,17,16,50)$. Reserve an additional 9,000,000 weight units for each of two possible special splits at caps four and five. The denominator k is 779,460,356 plus the worst ordinary reserve and these additional units. The special weight is the ordinary split weight plus $9000000/k$.

After subtracting $wP(0)$ for each weight as usual, let $U_i$ be the bound for an unsplit position before its separate response Fourier error and $V_i$ the nonnegative increase for the usual split price. Ordinary split prices include $1.000421\cdot2^{120-143}$ for the Fourier error. For a special split with bound $W_i$ after the same subtraction, add
$$
 \max(0,W_i-U_i-V_i)
$$
to the ordinary calculation. Charge twice the maximum of these increases over the three classes, including in the bound the ordinary split costs for the two targets. This only uses the inequality $U_i+V_i+(W_i-U_i-V_i)_+\ge W_i$ at a special target. The degree-four comparison at exponent 143 is unnecessary there.

The seven [costs](widths.log) are the earlier groups, new groups, ordinary split increase, special increase, remaining response Fourier allowance, other Fourier allowance and exclusions. Their rational sum rounded up gives Y in billionths. Use the [unchanged response X](../strips/README.md) for deficits up to 19. Round up
$$
 \Pr[H_3]\le10^{-9}+\frac{200}{199}(1/65536+X+Y)
$$
using the [separation argument](../separate/README.md). These are bounds on the original reached measure. They say nothing about a fixed setup seed or the other searches.


## Checks

[WindowChains.count](../pool/modules/WindowChains.lean) proves the interval count given increasing positions and starts. The same module checks the two projection inequalities under the stated dimension bounds, the weighted initial-sum comparison, the 85-bit implication and the four-deficit price implication. The physical identification, pivot construction, shifted subspaces, probability arguments and price correspondence are written proofs. Run `bash pooledcost/check.sh --kernel` at the research root for the executable calculations, the shared pool and the independent kernel replay.
