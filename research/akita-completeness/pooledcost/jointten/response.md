# A joint test for each of the four remaining response blocks

Use the [same observations in blocks 6–9](../pairgrid/rows.md#how-many-equations-concern-one-target). All native labels are active and deleting the first 640 big columns lowers the total of the two ranks by at most two. Write T for the native dual, H for its extension by the block's observations and Z for the dual supported in the first 640 addresses. The observation count beyond T is $\beta$. Thus
$$
 \dim(T\cap Z)\le2048,\qquad
 \dim(H\cap Z)\le s=2048+\beta .
$$
This time test the joint output of all ten targets of a block. The additional measurements fix every needed multiplier before drawing the L1 masks. Use [local passage](../residues/translation.md#keeping-a-total-function-of-the-tape) on these response slots.

## One character on all ten images

Fix a nonconstant character of the 1,280 output words. At fixed transcript and masks, translation on the uniform observation fiber kills this term unless its pullback belongs to $H\cap Z$. At a hit only one active target needs to be read, since supports are disjoint.

* If any target has both small components active, project to such a band, invert and retain the desired low planes. Use the real projection test with $k=1$, cap $P=s$.
* Otherwise take the direct sum G of paired subspaces using the active sign in each band, choosing either sign in a zero band. Simultaneous negacyclic shift by 64 on all big entries gives a space disjoint from G. This follows separately in each entry by the [paired shift calculation](../pairgrid/rows.md#how-many-equations-concern-one-target). The common native subspace $T\cap Z$ is shift invariant. Therefore
$$
 2\dim(G\cap H\cap Z)\le\dim(H\cap Z)+\beta\le s+\beta
$$
by [WindowSigns.sign](../pool/modules/WindowSigns.lean). Project to any active band, invert on that component and retain the paired low planes. Use $k=2$, cap $P=\lfloor(s+\beta)/2\rfloor$.

These caps are deterministic, so there is no choice of estimator based on the current setup. For a given frequency no union over bands or signs is necessary. The [two-divisor projection test](../pairgrid/projection.md) works on the projected hits since the low planes are those of the same actual response, and only the dimension bound has been used. Its conditional estimate is $A+B Y$ with $\mathbb E_{\rm raw}Y\le1$. Integrate over the unfiltered setup, for each fixed frequency. Thus each nonzero frequency in case k has absolute raw mean at most $\epsilon_k=A+B$ with local passage imposed. A zero source may be included. This only uses the Fourier estimate on the raw law.

| Block | $\beta$ | Cap at $k=1$ | Length | Cap at $k=2$ | Length |
|---:|---:|---:|---:|---:|---:|
| 6 | 3832 | 5880 | 7 | 4856 | 10 |
| 7 | 2813 | 4861 | 7 | 3837 | 9 |
| 8 and 9 | 2686 | 4734 | 7 | 3710 | 9 |

[The price calculation](joint_price.py) calls [window_rank.py](../pairgrid/window_rank.py) to check the strict minor inequalities and evaluate the projection estimates at these caps. It uses the sparse sums checked separately by [sparse_orders.py](../pairgrid/sparse_orders.py). The individual spectral estimates and the 4.1 bound for linked pairs come from [the digit spectrum](../../frequencies/README.md) and [the paired calculation](../centered/pricing.md#the-two-fourier-estimates).

## A polynomial for each plane

Use [the same plane coefficients](../pairgrid/price.md#remaining-response-positions) at the actual class of each target. In units of a thousandth of a score these give $a_i+r_i x+c_i x^2+d_i x^6$ with $x=(E-4816)/400$. Multiply all four coefficients at a target by its weight. Use weight three at global images 98 and 99 and one elsewhere, as required by the [column replacements](README.md#omitting-four-images). Write $m_2$ for the second moment of x on the independent balanced grid. Define, summing over the ten targets i and eight planes j,
$$
 C=8\sum_i(a_i+c_i m_2),\quad
 L=\sum_{i,j} r_i x_{ij},\quad
 G=\sum_{i,j} c_i(x_{ij}^2-m_2),\quad
 J=\sum_{i,j}d_i x_{ij}^6 .
$$
The weight of a reached prefix is $0\le u\le1$ from [the two-mean comparison](../eightrows/means.md). For the weighted sum z of these scores, and $h,k>0$,
$$
 1000u z\le (C+3h/4+k/2)u+L^4/(4h^3)+G^2/(2k)+J.
$$
Apply [JointScore.split](../pool/modules/JointScore.lean) using the even-power tangents and nonnegativity of J. The unweighted tests on the right are nonnegative. We can drop all other restrictions, keeping local passage and the first-success multiplier for these tests.

## Fourier norms with different signs in different bands

For each test $L^4,G^2,J$ compute its independent grid mean M, total Fourier norm bound N and restricted norm bound P on the frequencies with at most one active component per target. The resulting selected integral is at most
$$
 1.000421\left(\rho_{1280}M+\epsilon_1 N+\epsilon_2 P\right),
 \qquad \rho_n=q/(q-99n).
$$
The first term bounds the constant by grid density. The second can count every frequency. In the last term the sign choices are counted in the norm. Constants may be overcounted. The affine fiber argument applies before first success and after dropping other restrictions from each nonnegative test.

Use [the centered moment table](../centered/pricing.md#counting-mixed-moments-without-assuming-independent-planes). For a single target put $f=\sum_j x_j$ or $f=\sum_j(x_j^2-m_2)$, and use powers through 4 or 2 respectively. The table gives the exact grid moment $M_t$ of $f^t$ and an error $E_t$ for each sign. It bounds the absolute constant discrepancy **plus** the mass of the nonconstant linked frequencies on this sign. Indeed expand each paired factor into its reference constant and its Fourier remainder. Every term with a remainder enters the difference of convolutions. In the symmetric expansion group identical monomials before taking absolute coefficients. The two signs only meet at the zero character. Hence $|M_t|+2E_t$ bounds the restricted norm including the field constant, with value one at $t=0$.

Scale these lists by the corresponding powers of the coefficient at each target. For sums on disjoint target variables apply binomial convolution. This gives M from the signed grid moments, and P from the restricted masses by the triangle inequality. For N, take the sum of absolute polynomial coefficients evaluated at the [individual spectral bounds](../../frequencies/README.md), then take the required power. For J simply add the means and norms of the separate monomials, paying both linked signs on the nonconstant terms only. In particular the linked error for one sixth power at one sign is at most 5.478807, as [checked from the convolution](joint_price.log).

Set $w_0=.003982$. For a power n of 4 or 2 choose the parameter h or k to be the upward rounding to millionths of the n-th root of the last selected integral bound divided by $w_0$. This merely selects positive rational parameters. The final integral uses their exact coefficients without a lower bound on $v=\int u$. Divide the coefficients by 1,000 to restore score units. Together the four weighted response blocks contribute at most
$$
 .034444782v+.020981114w_0 .
$$
Without the extra copies, the sum of the two coefficients would be at most .043185009. These comparisons do not require independence between blocks or among the images within a block.
