# Pricing terms that lack the projection

For every fixed admitted root and ordinary query, the following bound keeps the **amount** of dependence left unaccounted for in the low-row covariance. No positive rank or activity assumption is required for this inequality. It does not bound the last integral uniformly by the target.

## Direct tests on a realized prefix

Expand the [centered product and two means](moments.md#center-the-square-before-comparing-columns). Use the same coefficient envelopes. Classify each term independently by its own projection tests. With at least three successes among the [twelve early and late blocks](projection.md#seven-more-blocks-before-the-setup-is-exposed), keep the projected estimate. With fewer, use the following direct alternatives.

**Sign terms.** Compute the actual joint phase $v_{bs}$ by adding the signed rows first. For $\rho_s=.245,.190,0$ on $0$–$120$, $121$–$125$ and $126$–$127$, respectively, put
$$
 L=\sum_{b,s}\rho_s(1-|\cos(\pi v_{bs}/128)|).
$$
By [the colex bound](../powers/argument.md#two-facts-about-the-colex-law) a nonconstant term costs at most its coefficient envelope times $e^{-L}$. The direct allowance is $e^{-34}$. Only the positive excess $(e^{-L}-e^{-34})_+$ needs to enter the residual. Any certified lower bound on $L$ suffices.

For a pure low phase, combine coinciding labels first. Divide all remaining low labels $a$ by their largest common power of two and XOR the parity rows with odd resulting labels. At each one in that vector the phase loss is at least $.076$, or at least $.292$ if the common power was at least two, by reduction modulo 128. Thus a weighted count $\sum \rho_s{\bf1}_{\rm XOR}$ of 447.369, or 116.439 respectively, pays the whole term. This checks up to four rows **across both columns**. Two separate within-column distances are insufficient. For mixed phases retain the leading rows in $L$ or use the [norm-gap estimate](../harmonics/argument.md#mixed-moments-with-the-low-pair) on their actual sum.

**Parity terms.** With no phase left, use the support bias of the one parity row, or the XOR of the two parity rows, for each block. Let $w$ be the number of ones in its 128 positions, including all rotations. In a colex layer with $a$ free positions and a choice of $k$, the number $x$ of ones in the free range satisfies $\max(0,w-128+a)\le x\le\min(w,a)$. Forced positions change only the sign. The absolute bias is bounded by
$$
 b(w)=\sum_{a,k}\frac{\pi_{ak}}{\binom ak}
   \max_x\left|\sum_{i=0}^k (-1)^i\binom xi\binom{a-x}{k-i}\right|.
$$
This follows by counting supports according to their intersection size. Use $(\prod_b b(w_b)-2^{-18})_+$ as the residual multiplier. Using the exact signed bias before taking absolute values is also valid. [The calculation](moments.log) verifies that **any one** of the following suffices for zero residual here.

* One block has at least 28 ones and 28 zeros.
* Two blocks each have at least 14 of each.
* Three blocks each have at least 10 of each.

For example the first criterion bounds the absolute bias by 0.000003183. The tests use a single mask shared by the rows. [A six-site check](controls.py) enumerates every parity pattern and both layers of its truncated colex support law.

## Integrated inequality

For the given pair put $D_{jl}$ equal to the sum of the absolute coefficient envelopes times these residual multipliers over its joint terms with too few projections. Let $d_j,d_l$ be the corresponding sums over their separate means. For the joint and two marginal absolute expectations use the following split.

1. Charge every sufficiently projected term by the previous AM–GM estimate on **its own** successful event. The integrated part of the joint cost and second norm of the marginal part are bounded by $dJ$ and $\sqrt d M$ from [centering and integration](moments.md#centering-and-integration). Each indicator can differ. All estimates are on nonnegative integrands.
2. The remaining terms contribute at most the direct allowances $T^2 e^{-34}+C^2 2^{-18}$ and $T e^{-34}+C2^{-18}$, plus the respective residuals. The total one-proposal measure is at most one.
3. Let $a,b$ be the two marginal charges including direct allowances and excluding residuals. Then $(a+d_j)(b+d_l)\le a^2+b^2+d_j^2+d_l^2$. This avoids any independence between the residual and the other mean.

Write $d=(199/108)D$ using the preselection of early blocks. The [arithmetic certificate](moments.py) gives
$$
 \frac{1.009}{10^{12}}\left[
 dJ+T^2 e^{-34}+C^2 2^{-18}
 +2\left(\sqrt d M+T e^{-34}+C2^{-18}\right)^2\right]
 \le 152207\cdot10^{-12}.
$$
The five-late-block version uses $d=5D/3$, threshold 32 and the bound $145469\cdot10^{-12}$. It has a different residual, since the eligible sets and the free allowances change.

Set $\Gamma_{jl}=(D_{jl}+d_j^2+d_l^2)/10^{12}$. This quantity is evaluated on the actual reached history. The 1.009 comparison was used solely for the other charges. For any history event $G$,
$$
 \int_{R_2,G}|\operatorname{Cov}_h(U_j,U_l)|\,d\Pr
 \le152207\cdot10^{-12}+\int_{R_2,G}\Gamma_{jl}\,d\Pr .
$$

If the [fourth moment certificate](../score/cubic.py#L17) for both columns bounds its returned unscaled fourth charge by $1.21\cdot10^{12}$, replace $\Gamma_{jl}$ by $\min(1.21,\Gamma_{jl})$. Indeed $10^{12}U_j^2=X_j^4+4X_j^3A_j+4X_j^2 A_j^2$. Its three upper charges occur in the certificate with at least those coefficients and the omitted charges are nonnegative. Cauchy–Schwarz bounds the absolute covariance by 1.21. This cap on the entire covariance also caps its residual since the other charges are nonnegative. A bound only on $E_h(X_j+A_j)^4$ would not by itself certify this cap.

## What is still needed

Use the [price weights and remaining gap](../pairmass/reduction.md#averaging-over-honest-histories) $c_j,r$ on $G$. They satisfy $0\le c_j\le.80202795$, $r\ge1100/11063$ because the other costs in the price test are nonnegative. In particular $c_jc_l/r\le6.5$. For $N=512$, define
$$
 \Xi=\int_{R_2,G}\frac{1}{N^2}\sum_{j\ne l}
           \frac{c_jc_l}{r}\,\Gamma_{jl}\,d\Pr .
$$
Use the cap only where justified. Bounding the price on the first charge by 6.5 and summing the ordered pairs gives
$$
 \int_{R_2,G}\frac{|C_U|}{r}\,d\Pr\le 10^{-6}+\Xi.
$$
Every pair may use a different set of projections and a different direct certificate. A crude alternative with the cap available is $\Xi\le1.21$ times the weighted mass of uncovered pairs. For the classes in [the root tests](projection.md#small-changes-in-one-tape-direction), all pairs have three good blocks outside a common exception of mass at most $2^{-32}$, so $\Xi\le1.21\cdot6.5\cdot2^{-32}<2\cdot10^{-7}$.

Small $\Xi$ for arbitrary fixed requests remains an open distribution problem. In particular a low-rank family may satisfy neither the repair test nor a large XOR count on some terms. The direct and rank tests do not assume that the other must succeed. The bound makes it possible to isolate the actual remaining terms before investing in a universal rank claim.
