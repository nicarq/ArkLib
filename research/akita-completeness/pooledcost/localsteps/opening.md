# Paying for erased words as units

Use the [joint image substitution](../grouped/opening.md) for block 15 through $\Delta=20$ with its loss $2^{-40}$ per target. All the lists, protected addresses, possible retained evaluation and choices of band and bundle are unchanged. The [earlier point argument](../overlap/opening.md#erasures-on-the-opening-bundles) now has $11774+1024\Delta\le32254$. The three quotas at 20 are 344, 367 and 478. Retain the same exclusions, rank-one counts and zero-frequency bounds. The [recalculation](common_steps.log) gives the good-point mean below $2^{-108}$ even with 478 erasures.

## Nonzero guess frequencies

As in [the earlier comparison](../overlap/opening.md#nonzero-guess-frequency), let $a_j=7c_j/54$ for the ten factors of one native word. For the ten shifted digit arguments put
$$
 V(x)=\prod_{j=0}^9 (1-a_j\sin^2(\pi x_j/q)),\qquad
 W(x)=\max(1/2,V(x)).
$$
On a retained word $V\le W$. On a missing word $1\le2W$. Therefore the whole product over retained words is bounded by the product of W over all words times $2^k$ for at most k erasures. This permits removing the indicators on this nonnegative bound even when the choice of erasures depends on the prior observations. We pay for the full list of possible bundles and the frequencies as in [the original count](../openings/opening.md#nonzero-frequencies-of-the-guessed-evaluations). The choice may depend on the observations but each summed term has a fixed bundle, frequency and point.

For each complete native group there are sixteen offsets. They use the same tuple of ten independent uniform differences of the $P_\theta$ readings of the unconditional tape. Each offset uses a translate of a nonzero scaling in each coordinate, on the eligible nonzero band as in that count. Distinct groups use disjoint such readings. The bound for **one** group is therefore, by Hölder over offsets,
$$
 \mathbb E\prod_{i=0}^{15} W(x_i)
 \le\prod_{i=0}^{15}\big(\mathbb E W(x_i)^{16}\big)^{1/16}
 \le 2^{-16}+\prod_{j=0}^9 B_j ,
$$
where $B_j=\sum_{l=0}^{16}\binom{16}l(-a_j/4)^l\binom{2l}l$. Indeed $W^{16}\le V^{16}+2^{-16}$, and the ten factors of $V^{16}$ have independent arguments at any single offset. No product law across offsets is used. [LocalStepBudget.restore](../pool/modules/LocalStepBudget.lean) checks the three envelope inequalities over the rationals. They follow over the reals by the same two cases.

With $Q=q^4$, the earlier upward rounding M of $\prod B_j$ on the $2^{-64}$ grid gives
$$
 3\cdot192\,q^3 Q^8 (M+2^{-16})^{185} 2^{478}<2^{-437}.
$$
The [arithmetic](common_steps.py) checks this as a rational inequality. Including the point-root loss, three times the good-point mean, $480q^{-16}$ and this term leaves the total absolute character bound below $2^{-107}$. Keep the substitution loss separate.

## Other substitution costs

For blocks 6 and 7–9 use the [shifted dimensions](../shifted/rotation.md) with the same omissions for **all** ranks of each Hankel tuple. Use the [paired payment](../coverage/last.md#substituting-b0-for-the-larger-deficits) for the singly omitted labels. In detail take $n=1408-p-11k$, $s=2n-2048+\Delta$, and let k count common omissions. For block 6 use $p=64$, $d=2047$ and $r=4s-\lfloor(2047+255n)/256\rfloor$. For blocks 7–9 use $p=96$, $d=511$ and $r=4s-511$. Let $t=\lfloor(8s-d)/2\rfloor$, $A=((63/100)2^{22})^{4(\Delta-2k)}$ and $v=q^{16}A4^{-4s}$. The cost per image is at most
$$
 2\frac{q^8-1}{q-1} A\big(4^{-r}+(q+1)4^{-t}\big)
 +4q^{16}4^{d-8s}A+4\cdot4^d\frac{v^2}{1-v}.
$$
The first term uses the two evaluation ranks from the shifted count. For all other tuples the same permitted addresses have formal rank at least $4hs-d$ at largest Hankel rank h, or $8s-d$ for two distinct rank-one directions. Restricting a band to h spanning offsets costs at most $4h(\Delta-2k)$ pairs. The proof of the paired payment uses only the protected addresses, scalar loss d, free dimension s and this rank count. All its other restrictions are unchanged. The displayed costs are below $2^{-656}$ and $2^{-1761}$ through twenty, respectively.

Keep exponent 96 for [block 14](../openings/opening.md), where the local deficit is bounded by the total. For [block 29](../coverage/last.md) use exponent 91 at twenty and [95 through nineteen](../coverage/last.md#smaller-exclusions-through-nineteen-missing-ranks). Keep per-image point, mask, boundary and substitution losses. The [placement script](placement.py) uses point exponents 34, 29, 21 through deficits 12, 15, 20, respectively. The mask exponent is 41 through nineteen and 29 at twenty. The boundary exponent is 120. The substitution exponent used on all fifty comparisons in 6–9 and 29 is 80 through nineteen and 54 at twenty.
