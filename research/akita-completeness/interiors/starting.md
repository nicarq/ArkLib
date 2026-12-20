# A direct test before minimizing the rank

Let $s\ge v$ be the two sign ranks after fixing the active target multipliers of a [window](../reverse/README.md#tests-before-observing-the-target). Use the earlier [endpoint-increment test](../residualrank/split.md#every-nonzero-endpoint-increment) first. Thus interiors span both ranks. This argument covers **every starting rank $s+v\ge5$**, even if some later contraction leaves just one direction. It does not use the eighth moment.

On the larger sign collect nonzero rows by projective class. In a class all rows are nonzero multiples of one linear form over the sign field. Absent rows can be held fixed. All tests are chosen from the linear maps and applied to the uniform affine law before selection.

## Singletons and isolated classes

If a singleton class is the target, group the other classes into five groups leaving it free on this sign. Whenever this grouping exists, hold the opposite sign fixed. A singleton interior uses the [paired estimate](../paired/README.md) on all 1,024 positions. An endpoint uses the ordinary [five-group estimate](../faces/README.md). A whole class can be assigned together.

Assume $s\ge3$. By [independent choice](../affine/bases.md#why-these-inequalities-give-the-bases) in five copies of the quotient by the target, the grouping succeeds unless at least six other distinct classes have quotient rank one together. Indeed any subset of rank at least two has five times its rank greater than eight. Failure thus requires a projective line through the target with at least seven distinct classes. At most two rows lie outside that line. Any singleton there passes the test since every other projective line meets the first in at most one class. Otherwise there is one repeated class outside, of size two. It can be moved alone by fixing the entire line. An isolated class of one or two products uses the [one-sign comparisons](quotients.md#nonmonomial-triples-on-one-sign).

In the absence of singletons there are at most four classes. If the classes are independent, each can be moved alone. Either some class has size at most two, or there are three classes of size three, using all nine rows. In this last case choose a class containing an endpoint, again a covered triple. Only $s=3$ with four classes remains.

## A two-row class containing an endpoint

For any chosen class, the other three can be grouped in two groups leaving it free. Two of the three have independent images in the quotient by the target, and the third has nonzero image. If a size-two class contains an endpoint, target that endpoint. For a nonmonomial ratio on this sign, add two input groups from the other member of the class and one group for the unused endpoint positions. This is an ordinary five-group split on 512 words.

For a monomial ratio, hold the opposite sign fixed. The two groups of other classes give a second-order cube on the whole chosen sign. Its scalar factors $H_i$ are products of digit phases on an endpoint and the other product at a permuted coordinate. For normalized Fourier coefficients,
$$
 M_2(H_i)=\sum_\xi|\widehat H_i(\xi)|^4
 \le\max_\xi|\widehat H_i(\xi)|^2
$$
by Parseval. If the other product is an interior, the supremum over offsets and frequencies is bounded by $Z_i$ from [the modulated comparison](../modulation/one.md). Its mean square is below $0.57$. Thus $|b|^4\le\prod_i Z_i^2$. On the original tape each input occurs at most twice, so after summing over assignments,
$$
 \mathbb E|b|\le \left(28\cdot1024q\,(0.57)^{512}\right)^{1/2}<2^{-184}.
$$
The assignment count includes the sign, both row indices and the monomial. If both are endpoints, use the two-phase bound in the last section instead.

## Three pairs of interiors

We now have at least eight nonzero rows on this sign. There are at most seven interiors. If no size-two class contains an endpoint, the four classes must be three pairs of interiors and a triple with the last interior and both endpoints. Indeed a class of size three forces nine rows. Any class outside the span of the other three could move alone, so assume every three classes are independent.

If one pair has just one member active on the opposite sign, target that member. Each other class leaves it free on the first sign and its partner leaves it free on the opposite one. Use the [mixed test](../faces/README.md). The same test works if the two members are independent on the opposite sign. Otherwise each pair is either inactive there or active parallel on both signs.

Suppose $v\ge2$. If the three pairs together have opposite rank at most one, choose an opposite-sign line fixing all three pairs and moving a row of the triple. It moves at most one interior and two endpoints. The one-sign tests apply. Otherwise choose two pairs active and nonparallel to each other on that sign. Call one pair $T,J$. The other is the first group, leaving $T$ free on both signs. Put the remaining pair and the triple together as the second group. It leaves $T$ free on the first sign. These two groups also exist if an active pair and an inactive pair are available. Use the inactive pair as the first group.

* If either multiplier between $T,J$ is nonmonomial, use the 512-word split of [the equality argument](theorem.md#the-split-used-in-the-small-cases). The two classes of input words, the target complement and the two groups above give five groups in total.
* If both are monomials and the whole multiplier is not a scalar cyclic shift, use both halves of $T$ as separate blocks. The two halves of $J$ as groups each leave both blocks separately free by the [opposite-wrap calculation](two.md#at-least-600-joint-kernel-pivots). The two groups above have the same property. The [two-block inequality](ranks.md#the-last-average-for-two-targets) for these four shifts bounds $|b|^{32}$ by 2,048 ordinary fifth moments.
* For the remaining aligned case use the next argument.

## One full shift suffices for an aligned pair

Regroup the phases of $T,J$ as a product of scalar pairs $H_i$ on all 2,048 coordinates of $T$, as in the [aligned estimate](../jointline/README.md). Its first shift is uniform on the whole product and the second is uniform on one sign. In the second-order cube, averaging the basepoint and the first shift gives
$$
 |b|^4\le \mathbb E_{w}\prod_{i=1}^{2048}
       |\mathbb E_x \Delta_{w_i}H_i(x)|^2 .
$$
Keep only the 1,024 low coordinates. Their steps are independent uniform, so this is at most the product of their $M_2(H_i)$. The same product bound holds directly for two retained endpoints moving by a monomial on one sign in the earlier two-group case.

Thus $|b|^{16}\le\prod_{i=1}^{1024} A_{c_i}(a_i,b_i)^8$. By the [two-carry bound](../jointline/blocks.md) and two-use Cauchy–Schwarz its mean for a fixed assignment is at most $(19/25)^{4096}$. There are at most $43\cdot2^{43}$ assignments. Allow 42 ordered interior pairs and one fixed endpoint order, with $2048(q-1)$ whole monomials or $2\cdot1024(q-1)$ sign monomials. The mean absolute bias with the test indicator is below $2^{-98}$. All these estimates take the setup mean after obtaining bounds independent of the affine offsets.

Consequently a starting rank at least five has a comparison. For $s=3$ and $v\le1$ only the exceptional arrangement of three pairs and a triple can require further work. [The controls](starting.py) check the integer cases, the grouping rules, the use of a single full shift and the new prices.
