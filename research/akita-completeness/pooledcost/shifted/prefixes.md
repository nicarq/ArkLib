# A restriction on each mask before pairing

For block 29 with $\Delta\le5$ use [the box comparison](../box/comparison.md) with [the stronger substitution](rotation.md) and the [ten-bit product estimate](../deficit/comparison.md#more-erasures-in-block-29). The latter means the exponent $10.1-.065L$ on nine common coordinates. We improve the disjoint-pair ranks used in the frequency sum. There is a new single-draw restriction, charged before Cauchy at mass at most $2^{-26}$ per output.

## Which draws to keep

Use the 43 reversed rows of one unselected L1 mask tuple, retaining the indexing of [the two-mask calculation](../box/masks.md). Require that on every set of twenty rows the first thirty coefficients have at least 64 nonzeros in total. Require also that no such set has all its first fifteen coefficients zero.

Each original row has $2^{98}$ equally likely supports, a subset of the size-31 supports on 127 locations. The number with j nonzeros in the first thirty is at most $\binom{30}j\binom{97}{31-j}$. The chance of discarding a tuple therefore is at most
$$
 \binom{43}{20}\left(
  2^{-1960}\sum_{k=0}^{63}[x^k]\left(
    \sum_{j=0}^{30}\binom{30}j\binom{97}{31-j}x^j\right)^{20}
  +p_{15}^{20}\right)<2^{-26},
 \qquad
 p_i=\min(1,2^{-98}\binom{127-i}{31}).
$$
Count all failure probabilities on the original independent mask law. Use the retained subprobability in the box inequality. Equivalently, normalize the restriction with mass w when positive, apply the inequality there and restore the factor $w^4$. Two factors pay for the two retained copies and the remaining $w^2\le1$ can be dropped on their nonnegative box average. The proof uses no independence within a retained tuple. All other restrictions and the B0 substitution keep their previous order.

## Matching retained draws

On two retained tuples there are twelve disjoint pairs of rows having rank at least $252-14-29=209$, outside raw probability $2^{-366}$. To prove this, greedily remove pairs for which the sum of the two maxima in [the rank formula](../box/masks.md#eleven-disjoint-row-pairs) is at most 43. Otherwise after at most eleven removals there is a set of 21 rows with no such pair.

Choose an anchor realizing the minimum order a on this set in either mask column. We have $a\le14$ by the fifteen-coefficient restriction. Freeze the two anchor values and the column of the pivot. For each of the other twenty rows with masks $(r,s)$ in that order, the elimination formula forces
$$
 s-rv\equiv0\bmod X^{30}
$$
where v is fixed by the anchor. Indeed any smaller order would give a good pair. Condition on their entire r values. This prescribes thirty coefficients of each s. A specified pattern with h nonzeros has probability at most
$$
 2^{-98-h}\binom{97}{31-h}
 \le p_{30}\left(\frac{31}{134}\right)^h.
$$
If the patterns are possible on the retained second column, together they contain at least 64 nonzeros. Thus the raw probability for these fixed choices is at most $p_{30}^{20}(31/134)^{64}$. This count uses independent unrestricted s rows after discarding the other conditions. Union over the twenty rows, 23 choices for the anchor and either pivot column gives
$$
 2\binom{43}{20}\cdot23 p_{30}^{20}(31/134)^{64}<2^{-366}.
$$

## Paying for erased words

There are at most $18(3322+5\cdot1024)=151956$ removed factors, with the same point exclusion $2^{-21}$. The [distance argument](../box/masks.md#distance-for-all-early-pairs) still costs $2^{-367}$ on the original draws. With 48 disjoint sets use $11/4$ bits per nonzero table for Hölder, giving 132 bits on raising to the 48th power. Thus we can extract
$$
 \lfloor 7.35\cdot2960-.065\cdot151956\rfloor=11878
$$
bits from the remaining sum. Each set has at least 418 independent coordinates and the contribution is at most
$$
 2^{-11878}Q^{86}(1+2^{-4})^{418}<2^{-830}.
$$
The [arithmetic](prefixes.py) includes this estimate, the two mask counts, the point collision and the terms without an early frequency. The [result](prefixes.log) is still a bias of at most $2^{-90}$ on the restricted measure. In addition to the new mask exclusion, pay $2^{-21}$ for the common point, $2^{-120}$ for the three varying coordinates and the raw loss in [the substitution table](rotation.md#surjectivity-of-the-b0-comparison).
