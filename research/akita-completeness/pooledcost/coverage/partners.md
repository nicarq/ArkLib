# Paying for an omitted image using the other cells in its columns

Keep the [physical classes and coordinates](../separate/prices.md#two-measured-quantities) and the [designated row](../rotations/grid.md) with energy 4,816 on structural zeros. Only classes 0–3 can contain an omission in this calculation. In particular both eight-column point comparisons remain unchanged.

## A deterministic column comparison

At a column of class i write $m=m_i$, $n=m-1$, $L=14336$, and use $B_i$ for the [convex lower polygon](../separate/prices.md#comparison-for-a-single-price) with $B_i(me)\le b_i(e)$ for each integer energy. Recall that the proof of the column comparison first bounds the guide by
$$
 d_i+a B_i(s)+\lambda c_i R^6/10^{26}
$$
at the actual sum s of enlarged image energies. Its later application of Jensen is where the individual prices originally entered. Use that argument unchanged on every unaffected column. On an affected column omit one specified cell, leaving energies $e_1,\ldots,e_n$. Put
$$
 h_i=\max_{e=0,\ldots,L}\left(B_i(L+ne)-\frac{3n}{m}b_i(e)\right).
$$
Since $s\le L+\sum e_t$ and $B_i$ is increasing and convex,
$$
 B_i(s)\le \frac1n\sum_t B_i(L+ne_t)
       \le h_i+\frac3m\sum_t b_i(e_t).
$$
Equivalently a supporting slope $c\ge0$ at s gives
$B_i(s)+c(L+ne_t-s)\le h_i+(3n/m)b_i(e_t)$ for each t. [ColumnPartners.replace](../pool/modules/ColumnPartners.lean) checks the conclusion from these inequalities. The [integer calculation](partners.py) finds each maximum on the full energy grid using the original rational polygon and verifies $h_i\ge0$. This maintains the nonnegativity needed at the [large levels](../rotations/retry.md#the-large-energies).

Use $A'$ equal to the sum of these new column payments and the original individual averages on all other columns, divided by 512. It is fixed before sampling the L2 proposal. It replaces $A^*$ in all nine retry inequalities simultaneously since every coefficient a is nonnegative. Hence [the original separation](../separate/split.md) applies at $(\sigma\mu,\sigma A')$ with $\sigma=.839$. The new image fee is $Y'=\int\min(1,\Psi(\sigma A'))$.

## Centering and placement

Image u occupies eight columns starting at $(3312+8u)\bmod512$. Two images share columns exactly when their indices agree modulo 64. All eight columns of an image have a common class. Let $z_u$ be the [centered eight-plane score](../bridge/README.md#what-to-measure), with the new enlarged designated energies. For omissions O with distinct residues let H be all other images at those residues. Write $B=19190611/32000000$ and keep the original references $\nu_i$. By [ColumnPartners.center](../pool/modules/ColumnPartners.lean),
$$
 A'=B+\sum_{u\in O}D_{i(u)}+\sum_{u\notin O}z_u+2\sum_{u\in H} z_u,
 \qquad D_i=\frac{h_i+(3n/m-1)\nu_i}{64}.
$$
The factor $1/64$ comes from the eight affected columns. All enlarged structural-zero scores are nonpositive. Keep the same upper bound zero there.

| Class | Upper bound on $h_i$ | Upper bound on $D_i$ |
|---|---:|---:|
| 0 | 2.700854546 | .066927237 |
| 1 | 2.260333334 | .044702142 |
| 2 | 2.208894118 | .045141568 |
| 3 | 2.190740541 | .044410246 |

All omissions are in a single block of ten images. Use the [order by decreasing intersection dimension](../lanes/projections.md#a-second-estimate-for-a-small-intersection), breaking ties by index. The order and the number omitted depend only on the fixed root. The label sets for blocks 6 and 9 are disjoint, as [checked by enumeration](partners.py). In each large field the spaces of their row relations extend by zero into the full relation space and have zero intersection. Thus $\delta_6+\delta_9\le\Delta$.

## Which images need a different test

Use the following cases. A split count refers to the next positions in the indicated order after omitting the first entries in that block. Counts include the one special split.

| Case | Condition | Omit | Split in blocks 6, 8, 9 | Upper bound on $\sigma(B+\sum D_i)$ | Center a |
|---|---|---|---|---:|---:|
| I | $\Delta\le5$ | first two of 6 | 8, 2, 3 | .578902 | .600 |
| II | $\Delta\le6,\ \delta_9\le5$ | first three of 6 | 7, 3, 3 | .616776 | .620 |
| III | $\Delta\le6,\ \delta_9=6$ | first two of 9 | 0, 3, 2 | .615458 | .620 |

In case III necessarily $\delta_6=0$. Compute the center bound with the largest applicable increments among the ten positions. Use the physical occupancy limits even if another ordering would be more costly.

Retain the [198 prior assignments](../bridge/comparison.md). For the other 102 images use the following rules excluding the omissions.

* For the response images use the [projection estimates](../lanes/projections.md). For the position with k earlier targets use the better of the unqualified estimate and, for $k>0$, that using $z\le\lfloor32768/(k+1)\rfloor$. Check each allowed local deficit separately at each position. A direct estimate has exponents at least 143 on two components and 14 on one.
* Every ordinary split needs only exponent 140 on two components. In case II the first remaining position of block 6 has exponent at least 99, so use the [special quadratic](../lanes/README.md#a-lower-degree-price-for-two-targets) at exponent 85. No one-component estimate is needed for either kind of split. The nonconstant characters on a half all have two active components.
* For the last three blocks 14, 15 and 29 use respectively the [local opening estimate](../openings/opening.md), the [shifted substitution](../shifted/rotation.md) and [weighted erasures](last.md) at exponents 96, 100 and 95 on all nonconstant characters.

For blocks 6–9 and 29 there are fifty B0 failure payments at most $2^{-160}$ by [the shifted calculation](../shifted/rotation.log), which even permits eight missing ranks. Block 15 uses ten payments of $2^{-34}$. Block 29 additionally uses two exclusions of $2^{-41}$ and one of $2^{-120}$ per target. Their total after [first-success transport](../guards.md) is at most
$$
 1.000421\left(50\cdot2^{-160}
       +10(2^{-34}+2\cdot2^{-41}+2^{-120})\right).
$$
Use the union on the clipped price, counting an excluded history only once per indicated test even when its price is copied. The other terms are nonnegative comparisons on the extended one-proposal laws. They drop unrelated exclusions only after this step.

## Weights including the extra copies

Use the [verified polynomial](../bridge/comparison.md#one-supporting-line-for-the-full-sum) for share one and center a. For each group with weight $w>0$ before scaling, take the same centered upper test $v+e$ with $e\ge0$. Include copies twice where needed. Suppose $\sigma\sum w\le1$. Applying the single line $l+mx$ active at $\sigma A'$ gives
$$
 \Psi(\sigma A')\le P(0)(1-\sigma\textstyle\sum w)
       +\sigma\sum\left(wP(20v/w)+44e\right).
$$
Indeed the centered constant is at most a, slopes are nonnegative and at most 44, and the ratio of score to weight is unchanged on multiplying both by $\sigma$. See [ColumnPartners.weights](../pool/modules/ColumnPartners.lean) applied to the original group tests. The unused fraction is deterministic. Its upper payment uses mass one even on a subprobability.

Use integer sizes divided by k for w. Start with the [previous total allowance](../lanes/README.md#adding-the-charges) of 779,460,356 including the omitted positions. For each split use the previous class increments $10^5(32,15,17,16,50)$, adding 9,000,000 once in case II. Use the maximum sum for the indicated number of splits in each block. Each of the two extra copies of every member of H has size v from this table. There are at most $4|O|$ such images before repetition.

| Case | k | Extra size v | Upper bound on total sizes | Upper bound times $\sigma$, rounded up |
|---|---:|---:|---:|---:|
| I | 730000000 | 3500000 | 859660356 | 721255039 |
| II | 750000000 | 3000000 | 884760356 | 742313939 |
| III | 750000000 | 5000000 | 870660356 | 730484039 |

In each case the last number is below k. Now fix the exact assignments before integrating. For the original groups subtract $wP(0)$ from the upper payment for each group when collecting the constant as $P(0)$. The [198-image method](../bridge/allowance.py) uses share $438513772/k$ with the same polynomial. Remove its initial share times $P(0)$ from the total of its first four terms. Keep its entire loss term separately at full price, including its Fourier allowance.

For the 102 positions, the [unsplit upper payments](../residues/expanded.py) after subtracting $wP(0)$ are all nonnegative before the separate spectral errors. Hence it is safe to include them for omitted positions too. Apply the split increases of [the earlier calculation](../lanes/README.md#adding-the-charges), with the ordinary allowance raised to $1.000421\cdot 2^{120-140}$ on top of the [original half test](../deficit/halves.py). The special increase again uses the positive part after the ordinary increase. Pay the direct spectral allowance up to 72 times at the largest class price and the three later allowances ten times each.

## The companions

For extra copies ignore the subtraction of $wP(0)$. This permits bounding the new nonnegative tests by larger collections. The physical companions of u are exactly the indices $t\ne u$ between 0 and 299 congruent to u modulo 64. The possible blocks are as follows. Each column in the table lists alternatives, with at most one entry from each column for each omitted image.

| Omission block | Response | First opening or product | Whole product | Last product or quotient |
|---|---|---|---|---|
| 6 | 0 or absent | 12 or 13 | 18 or 19 | 25 or 26 |
| 9 | 2 or 3 | 15 or 16 | 21 or 22 | 28 or 29 |

Pay the following upper bounds once per copy.

1. Per omission pay for two individual whole images from blocks 12, 13 or 16–22, taking the largest price over its possible classes. For each such image the [whole group comparison](../../halfrows/README.md#the-price-of-140-images) applies to a nonnegative test on any one of its ten fixed images. Use the larger of $wP(0)$ and the grid mean on the actual centered tariff, with the density and transport of the whole group.
2. Pay also for one direct response with the same 143 and 14 exponents, even if absent. These estimates hold for **each** fixed target in blocks 0, 2 and 3 regardless of its earlier assignment. For case III also pay for one extra late image per omission with exponents 95,95, since blocks 15 and 29 cannot both occur for one omission. Use the corresponding physical-class grid and error calculations on the new weights.
3. For windows pay for **all ten images** of each of 25 and 26 in cases I and II, or of 28 in case III. This enlargement is made only after the unused coefficient has been accounted for. The copied indices are distinct within a copy. Keep the original four whole choices and six residual positions in each enlarged window. Drop all unneeded membership indicators from nonnegative tests. Use the individual whole-image means for the first four under their joint comparison. For the other six use [the window comparison](../bridge/comparison.md#comparison-on-the-original-output-law) at the new weight, retaining the placement restrictions required on each fixed character. Compute its norm ratio t with only these windows in the sum and maxima. Equivalently set the tests on the other windows to zero. Charge the resulting full $140(1+t)$ billionths per copy and a further $2^{-76}$ for whole-group exceptions.

The [log](partners.log) lists $P(0)$, the 198 prior and 102 new payments after the indicated subtractions, ordinary and special increments, direct and late spectral allowances, then the additional fixed and window payments including both copies. Multiply all except $P(0)$ by $\sigma$. The last three terms, for prior errors, the displayed union and extra errors, enter in full. In particular no excluded mass is discounted. Round after adding the exact fractions to obtain $Y'$.
