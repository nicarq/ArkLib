# Prefix events for the local price test

Use [the price test](README.md). Fix an admitted root and ordinary query before setup and use [the reached-mass convention](../sixth/README.md#keeping-the-reached-measure). Only the first-passing law in that section is needed here. There is no assumption on the 39 image groups.

## Joint and separate low comparisons

Use a side w and retain the $l$ late comparisons in [the local tests](../windows/local.md) at $l=4$ or 5. The local tests give uniformity on their own fibers before the unrelated restrictions. They do not give conditional uniformity given the full $T_0$. For the additional mixed low error, use just the one specified late block for the four needed rows. These choices apply for all 512 columns. The same tests with the column shifted give the two high sides.

For the [signed power calculation](../sixth/paired.md), keep the l late T1 cells and four low L1 cells of just one middle channel at a time. Omit every early factor. For the L1 cells there are two cases.

* Under the deficit bound, the larger rank is at least 1,001. The proof for [four simultaneous low cells](../basis/cells.md#four-simultaneous-low-cells) uses a basis of this field with at most 23 dependent rows. The pivot projection of the native words uses the fixed opposite factor. The proof of that comparison needs no tail condition. Its error on a fixed test in $[0,1]$ after taking the setup mean is at most $2^{-153}$.
* Under the local tests alone, retain the single-sign rank of 21 on the labels of each L1 column. Extend those 21 rows to a basis in that sign, fixing the whole opposite field. [The single-cell proof](../basis/cells.md#one-low-cell) uses just these rows and gives error at most $2^{-300}$ on each fixed test. The signs may be chosen separately. If $G_b$ is the product on low block b in the carried character bound, use $\prod_b G_b^s\le\frac14\sum_b G_b^{4s}$. The four terms now use one cell each.

For either case average the fixed low test first on raw L1 masks. When estimating its error discard all late factors by their bound one. For the constant grid mean apply the l-row projection to the late factors on their local observations. Thus with positive frequencies at m distinct sites and respective upper grid factors $a_j,b_j$ for late and low, the powered bound is at most
$$
 \tau\left(\prod_{j=1}^m(a_j b_j)^s+2^{-134}\right)
 \le \tau\prod_{j=1}^m ((a_j b_j)^{ms}+2^{-134})^{1/m}.
$$
Here $b_j$ is the four-block factor with read exponent m in the first case. It uses one block with power $4s$ and the s-th root in the second case. The inequality is Hölder on two terms. The common density covers earlier selection and the late grid, $(251/250)(2^{32}/q)^{5\cdot128}<201/200$. The error budget readily covers the two raw errors after selection. All estimates are for fixed character and exponent before applying the nonnegative event majorants. The exponent s may then be minimized separately at each event mass.

Use the [distinct residue grouping and signed deletions](../sixth/paired.md) without change. In the low error use $P_k=$ `pair(k,1)` since only one mixed block is used. This requires no observations at the other l late blocks. No signs are deleted in the low error. This yields nonnegative upper envelopes for the signed moments $r_j$ of $X+2Y_i$, $y_j$ of $2Y_i$ and $\ell_j$ of X through order four. As there, $X$ is the whole low pair centered at 9632 and $Y_i$ one middle side centered at 4816. These moment symbols denote **upper bounds on the event means of the envelopes**, not bounds on every prefix. They also apply on the high plane.

## Opening and high resources

For ordinary openings with $\Delta\le47$, [the projection proof](../basis/projections.md#ordinary-openings-and-the-dense-e1-charge) for 0–11 and 14–15 uses only the active count and deficit bound. In blocks 16–22 each source consists of fixed-input T1 products on complete or half rows. Use the [individual live-half projection](../../shifts/argument.md) if any such row is live, otherwise replace its opening by the center. In 23–29 there is at least one half of a row between 66 and 108. At most 23 labels vanish so no such row can vanish structurally, since $11\cdot23<256$. The live-half argument on its own observations applies without tail repair. Use the same ordinary opening loss as [the earlier count](../basis/observations.py). For just the local tests there are no ordinary openings.

Take $N=157353$. For the upper means of the second and fourth mask moments before the high correction use $R_2=r_2$, $R_4=r_4$ unless the ordinary opening O is present. In that case take
$$
 R_2=r_2+0.002\sqrt{r_2}+N,\qquad
 R_4=r_4+0.004r_4^{3/4}+6Nr_2+4\cdot4300000 r_1+3N^2 .
$$
The linear term in O uses Hölder on the other factor. Its cubic moment is nonnegative and at most 4,300,000 by [the opening calculation](../sixth/README.md#mean-bounds-on-arbitrary-events), so the nonnegative signed first-moment envelope suffices. The mean comparison adds at most 0.001. The point is still independent of masks at a fixed prefix, after replacing the binary term by the cap. Use the two estimates for $X+2Y_i+O$ by Minkowski on their average and Jensen on the event.

For each high channel use [the address counts](../../fullcost/price.py) in `shape` plus 26 further T1 cells. Charge every T1 cell separately with the marginal comparison up to row 108, permitting a structural zero. Charge the eight low L1 cells individually by the comparison in the first section, and the eight high L1 cells by [the earlier high cap](../../fullcost/estimates.md). Use the binary and zero entries directly.

* With the deficit, take [the eight middle resources](../basis/cells.md#eight-carried-middle-cells). This needs only a basis in the larger field and the loss count across the disjoint labels. For the dense E1 entries charge one at the cap and the others by the single-label bound in [the defect count](../basis/projections.md#ordinary-openings-and-the-dense-e1-charge).
* With just the local tests take all eight middle L1 entries and all dense E1 entries at the cap.

Always charge other entries at the cap. At event mass p use $p\wedge(1/8)$ for high resources. This also bounds larger event means by taking the upper part of the event with fractional boundary weights. Take the maximum over all distinct layouts from the 512 positions separately for the energy and spectral sums u and v. The [whole quadratic estimate](../../sparsecost/pricing.md#high-center-and-fluctuations) gives mean scale $a=(601/4300800)v$ and mean height at most $6405/32+(2267/2150400)u$. The cap on u gives $h\le1108$.

Since the centered terms $Z,J$ have mask mean zero, use
$$
 r_1+0.001\,1_{\rm ordinary}+(5/4096)(16y_1+\ell_1)
$$
for the event mean of the positive conditional mean, by the pointwise nonnegative envelopes. For the event means of the second and fourth mask norms use
$$
 R_k^{1/k}+\eta_k a+j_k+(5/4096)(16 y_k^{1/k}+\ell_k^{1/k}),
 \qquad k=2,4,
$$
where [the edge constants](../edge/README.md) are $(\eta_2,j_2)=(.98015,1.84961)$ and $(\eta_4,j_4)=(1.69771,2.43396)$. All three statistics are bounded by 51,000 using the earlier deterministic norm calculation. [event_lists.py](event_lists.py) evaluates these means at all 481 initial masses. [check_dual.py](check_dual.py) checks the increasing list of mean bounds and the required initial integrals of their decreasing majorants.
