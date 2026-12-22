# Changes to the image comparisons for three missing ranks

Fix an admitted request, ordinary query and setup-independent early coins as in the [full-rank proof](../box/comparison.md), leaving the point of the L0 Stage 2 sumcheck fresh. Retain the passing L0 restriction. Assume only $\Delta\le3$ as defined in [the row calculation](pairs.md). Each comparison uses one unselected proposal per earlier level. We preserve the original joint laws and charge the indicated exclusions on the clipped price before taking a Fourier estimate. Write $q=2^{32}-99$ and $Q=q^4$.

## Ordinary products in the response and last blocks

For the [B0 substitution](../strips/repair.md#dimensions-available-for-b0) we have $\Lambda\le2048+21\Delta\le2111$. Indeed the loss on the tail alone is at most $2048-\Delta$. Choose variations that exclude the eleven addresses of **every** residue containing an omitted label in either basis. The remaining digit variables come from good products. For H protected addresses let $s=2(1408-H)-2111$. Let d count the additional scalar measurements.

| Block | H at most | s at least | d | Raw loss per image |
|---|---:|---:|---:|---:|
| 6 | 64 | 577 | 2047 | $2^{-200}$ |
| 7 through 9 | 96 | 513 | 511 | $2^{-200}$ |
| 29 | 34 | 637 | 2558 | $2^{-21}$ |

For the first two rows, tuples using only one evaluation at Hankel rank one cost at most $2(q+1)q^8 4^{d-4s}$. For the last row use [the paired-digit proof](pairs.md#one-common-evaluation-in-block-29) at that step. For the other rank-one tuples at least two different evaluations occur on distinct bands, giving rank at least $8s-d$. For largest Hankel rank $r\ge2$ the original rank bound is $4rs-d$. Thus in all three rows the additional charge is at most
$$
 4q^{16}4^{d-8s}+4\sum_{r\ge2} q^{16r}4^{d-4rs}.
$$
For block 29 this is below $2^{-21}/10$. [capacity.py](capacity.py) verifies the totals, with [pairs.py](pairs.py) supplying the remaining term. These bounds use the original protected addresses and observations. In block 29 make the substitution on the nonnegative fourth-power bound, as in [the two applications of Cauchy](../box/comparison.md#the-restriction-before-averaging). For the response blocks apply [the translated correlation](../residues/translation.md) on the substituted measure, with the actual local deficits.

## Opening blocks

Block 14 uses the [local deficit bound](../openings/opening.md) of at most 55 on 710 labels. Restricting a matrix to a subset of its rows can only decrease its row deficit. Thus the bias bound $2^{-96}$ applies.

For block 15 use [the projection construction](../openings/projection.md), excluding all missed residues as above. After the extra five products,
$$
 s\ge 2(1408-96)-(2048+21\Delta)-10\ge503.
$$
Good labels still supply the full grid used in the count on the allowed addresses. The 600 threshold for a special evaluation remains valid, since $8s-2558-600\ge600$. The [same failure formula](../openings/projection.md#substitution-on-the-original-law) is below $2^{-680}$. Retain the whole projected map on **all** chunks for the special evaluation, including any excluded addresses. Its additional cost on the variations is below 600 by the definition of the special point.

After substitution add $1024\Delta$ to the native codimensions in [the lists of observations](../openings/opening.md#the-list-of-observations). Indeed the full native rank has that deficiency, fixing the words outside the selected list can only lower it, and every additional affine observation costs at most one. Write k for the quota in the finite nonzero special case and j for the other cases.

| Deficit at most | k | j | Lower bound on $192k-2(23038+1024\Delta)-3\cdot1529$ | Exponent on $\mathbb E G$ | Bias exponent |
|---|---:|---:|---:|---:|---:|
| 2 | 286 | 163 | 153 | 91 | 89 |
| 3 | 297 | 175 | 217 | 89 | 87 |

In both rows $180j>2(11774+8+764+1024\Delta)$. Thus the [adaptive selections](../openings/pivots.md) exist for every guess. Use the [opening multiplier sum](../openings/sums.md) with the new quotas. In the nonzero guess frequencies restore at most $10k$ factors on the chosen bundle. The unconditional chunk map for the point still has uniform independent coordinates because the original U has that law. The [resulting charge](../openings/opening.md#nonzero-frequencies-of-the-guessed-evaluations) is at most
$$
 3\cdot192 q^3Q^8(200/181)^{10k}
 \left(\mathbb E_{t\in F}(1-(19/200)\sin^2(\pi t/q))^{16}\right)^{1850}
 <2^{-130}.
$$
Add $3\mathbb E G+480q^{-16}$ for the other terms. [The log](capacity.log) checks the claimed exponents at each quota.

## More erasures in block 29

Use [the same factorization, four consistency arrays and expansion](../box/comparison.md). The affine observations after substituting B0 now have total native codimension
$$
 c\le3322+1024\Delta\le6394.
$$
As above the $1024\Delta$ accounts for missing native rank before any observations. Of ten consecutive differences per erased word at least one has layer seven, already omitted in the [cube product](../box/cubes.md#factors-in-one-table). Thus the total number of removed factors is at most $18c\le115092$.

We replace that product estimate by
$$
 \prod_{h,i}\left(1-c_l\sin^2(\pi\tau(\alpha\beta_{h,i})/q)\right)
 \le 2^{-10.1+.065L}\qquad(\alpha\ne0)
$$
for a table with L factors erased. This holds simultaneously except on common-point probability at most $2^{-21}$.

To see this, use [the power moment and rank-one table count](../box/cubes.md#power-moments). Improve just the one-bit count. For a fixed layout on a split of one slot bit let the two slices have lower weight bounds $d_1\le d_2$, with weights the negative binary logarithms of the maximum atoms. If the lighter slice vanishes, pay $2^{-d_1}$. Otherwise it determines the heavier slice up to a scalar, possibly zero. A nonzero index in the lighter slice supplies the ratio, so at most $x^2$ nonzero choices suffice, $x=2p+1$. Pay $(1+x^2)2^{-d_2}$ for this alternative. For the four low bits use the equal slice weights, hence pay $(2+x^2)2^{-S/2}$ per bit with S the total. Sum within each layout before maximizing over the 29 layouts. Higher splits and restoration use the original upper bounds.

[The arithmetic](powers.py) verifies a moment strictly below $2^{-37-p(10.1-.065L)}$ for every L up through 155, with p from 8 to 22. Beyond 155 the product is at most one. Markov and the union over $38528<2^{16}$ tables give the stated common-point exclusion. As before the erasures depend only on observations made before the point.

Use the unchanged [mask distance calculation](../box/masks.md#distance-for-all-early-pairs) of 740. For eleven disjoint row pairs require now a rank of 201, hence loss at most 51 in [the two-row formula](../box/masks.md#eleven-disjoint-row-pairs). Use the same anchor argument on 23 rows with cutoff 26. Either every initial order is at least 26 or there is an anchor of order $a\le25$. Absence of a good pair forces the other row's two orders to be at least a and $38-(a-14)_+$ after elimination, respectively. The latter is at least a. The resulting probability of matching failure satisfies
$$
 \binom{43}{23}\left(p_{26}^{46}+
 23\sum_{a=0}^{25}(p_a p_{38-(a-14)_+})^{22}\right)<2^{-362}.
$$

For the frequencies with an early coefficient, at least $4\cdot740=2960$ table entries are nonzero. Keep three bits per such entry for the sum and extract
$$
 \lfloor 7.1\cdot2960-.065\cdot115092\rfloor=13535
$$
bits. In each of 44 disjoint sets use $402=2\cdot201$ independent coordinates. The [same Hölder bound](../box/comparison.md#the-remaining-sum) is at most
$$
 2^{-13535}Q^{102}(1+2^{-4})^{402}<2^{-440}.
$$
Finally, $q^{-20}\le2^{-630}$ for the terms supported on the later coordinates and $(Q-2)^{-3}\le2^{-383}$ for point collision. These two contributions plus $2^{-367}+2^{-362}+2^{-440}$ total less than $2^{-360}$ by [the exact check](powers.log). The character bias on the restricted measure therefore remains at most $2^{-90}$. Exclusions per image are at most $2^{-21}$ twice and $2^{-120}$ once, the last for the three varying coordinates.
