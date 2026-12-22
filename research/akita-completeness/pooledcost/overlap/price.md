# Prices with and without two omissions

Use the [finite sampling argument](../population/prices.md) on the actual reached history throughout. In particular use its designated energy bound $U=7800$, its total exception $2307/10^9$ and the [same weights and response charges](../population/choices.log). For the four rows below choose $\alpha$ for images, $\ell$ for responses and an upper center c **before** scaling.

| Case | Hypotheses | Omit | $\alpha$ | $\ell$ | c |
|---|---|---|---:|---:|---:|
| I | $\Delta\le9$ | none | .795 | .655 | .600 |
| II | $\Delta\le10$ and $\delta_6,\delta_9\le9$ | none | .795 | .655 | .600 |
| III | $\Delta\le10$ and $\delta_6=10$ | first two in 6 | .755 | .850 | .690 |
| IV | $\Delta\le10$ and $\delta_9=10$ | first two in 9 | .755 | .850 | .734 |

The local deficit $\delta_b$ is the sum over the two fields of the deficits of the 128 labels touching block b. Each block orders its ten targets by decreasing intersection z as in [the boundary argument](../affine/boundary.md), breaking ties by index. Blocks 6 and 9 have disjoint labels, so their deficits sum to at most $\Delta$. Cases II–IV cover the cap ten.

## The new column payments

Use the [partner comparison](../coverage/partners.md) on omitted images, with its polygon replaced by [the designated-row function](../population/prices.md#the-designated-row-also-limits-the-image-sum) $D_i$. In class i there are $m=m_i$ images in a column. Put $n=m-1$ and $L=14336$. Use the piecewise linear interpolation of $D_i$ on the integers through $nL+U$ and extend the last chord to $mL$, obtaining an increasing convex function J. Only values on the original integer domain enter the guide. Set
$$
 h_i=\max_{0\le e\le L,\ e\text{ integer}}
   (J(L+ne)-(3n/m)b_i(e)).
$$
When omitting a cell, let $e_t$ be the other n enlarged energies in its column and s the sum including the omitted energy. On the retained law
$$
 D_i(s)=J(s)\le J(L+\sum_t e_t)
 \le\sum_t J(L+ne_t)/n\le h_i+(3/m)\sum_t b_i(e_t).
$$
This applies even when the omitted cell itself is designated. All relevant $h_i$ are positive. The physical classes of omissions are in 0–3 so the point comparison in class 4 is unchanged.

Let $B=19190611/32000000$, and let $z_u$ be the same centered eight-plane score as in the [original assignments](../bridge/README.md#what-to-measure). The two omitted images O occupy distinct residues mod 64. Let H denote the remaining images at those residues. After division by 512 and centering the new image sum is
$$
 A'=B+\sum_{u\in O} [h_i+(3n/m-1)\nu_i]/64+
            \sum_{u\notin O} z_u+2\sum_{u\in H}z_u .
$$
The i in the first sum is the physical class of u. This uses [ColumnPartners.replace and center](../pool/modules/ColumnPartners.lean). For cases I and II both O and H are empty. The unscaled constant in front of the centered sums is at most c. [payments.py](payments.py) checks this with the actual multiplicities and all 14,337 integer energy values, giving upper bounds .689990 and .733562 for the two cases with omissions. Use $A'$ in every supporting inequality of the finite sampling argument. All coefficients are nonnegative and the new column comparison holds at the step bounding $D_i(s)$.

## Paying for the additional positions

Keep all [198 earlier assignments](../bridge/comparison.md). The remaining 102 consist of four images in blocks 0–5,10,11 and ten each in 6–9,14,15,29. Omitted images all belong to these additional positions. For each response block use [the row table](subset.log) on all ten targets. The one-component threshold 14 uses the better of the [original and boundary-shifted affine estimates](../affine/rows.md). Apply the following to each non-omitted additional response position.

* At exponents 143 and 14 for two and one components respectively, pay the [usual direct test](../affine/price.md). If only the two-component bound 143 is available use [the ordinary split](../deficit/README.md#two-half-tests-on-a-single-image).
* At two-component exponent 85, use the [upper quadratic on each half](../lanes/README.md#a-lower-degree-price-for-two-targets). The quadratic check in [widths.py](../lanes/widths.py) now runs on **all five** classes. The grid moments and absolute Fourier norms use the individual coefficients printed in [the new log](payments.log).
* At exponent 50, 55 or 65, use the same upper quadratic on each half and the degree-four polynomial below. The two-component bound suffices because every nonconstant character supported on the half uses both components.

For the 30 later images apply [the opening comparison and the block 29 check](opening.md) with exponents 96,107,95, respectively. Pay the exclusions on the clipped term once. Their contribution before the transport factor is at most
$$
 50\cdot2^{-160}+10(2^{-40}+2^{-34}+2^{-41}+2^{-120}).
$$
The 50 B0 losses are in blocks 6–9 and 29. The last four terms represent the block 15 B0 loss, block 29 point and mask losses, and its boundary loss.

## Two polynomials

Use $P(x)=10^{-15}(p_0+p_1x+p_2x^2+p_6x^6)$ and replace its last power $x^6$ with $19^2x^4$ to form Q.

| Case | $p_0$ | $p_1$ | $p_2$ | $p_6$ |
|---|---:|---:|---:|---:|
| I, II | 116243088259 | 104826120066 | 20953746057 | 228456397 |
| III | 227826436504 | 179882738160 | 29179619995 | 253903033 |
| IV | 417028111649 | 238073862807 | 24324207164 | 356509409 |

The same [exact interval test](../affine/price.md#the-common-polynomial) checks $P(x)\ge l+m\alpha(c+x/20)$ for every supporting line of $\Psi$. These inequalities also hold for Q. On $[-19,19]$ this follows directly from $Q\ge P$. At the two ends the slopes of Q bracket all the line slopes, so convexity suffices outside. [ReducedPrice.lower](../pool/modules/ReducedPrice.lean) checks this implication. In particular all tests are nonnegative. Use Q only at the three lowest positive exponents listed above.

As in [ScaledLine.support](../pool/modules/ScaledLine.lean) take the same active line throughout, with weight w on a centered upper test $v+e$ with $e\ge0$. Charge $wP(20v/w)+44e$, using Q instead where indicated. Both polynomials have the same value at zero for unused weight. Two half tests have weight $w/2$ each on the two doubled energies. For a split at exponent b with polynomial R and the centered plane majorant of the chosen degree, use its exact grid moments and norm to give the total price less $wP(0)$:
$$
 1.000421\,w[\rho_{128}\mathbb E_{\rm grid} R(20v/w)
       +2^{-b}R(20N/(512m_iw))]-wP(0).
$$
Here N bounds the absolute Fourier norm of the centered eight-plane numerator as in [the half test](../deficit/README.md#two-half-tests-on-a-single-image). The coefficients are nonnegative so the norm estimate uses direct substitution. This computation retains the actual upper norm at each weight.

## Weights and profiles

Use the [adjacent-pair enumeration](../affine/price.md#positions-and-counts) with repetition and padding. In each field choose a root row basis. A missing label touches one or two adjacent blocks. Enlarge a singleton to an adjacent pair. The number of hits on a block upper bounds its local deficit. For cases I and II truncate the counts on 6 and 9 at nine. In cases III and IV every one of the ten omissions must touch the indicated block. Thus only the two edges incident to that block are needed and blocks 0,2,3 have deficit zero.

For each padded count the required positive exponents in the table are no stronger than for the actual count, and the split count bound is nondecreasing. The script checks these facts including the possible zero entries, which represent the omissions. For each upper profile one may use its weaker positive exponent on each of the corresponding leading positions, adding further ordinary splits when needed for the one-component threshold. In blocks with only four additional positions, only a subset of these leading positions may actually need payment. All increases used in the maximizations are nonnegative.


Start with 779460356 weight units. Add the largest ordinary split reserve over all profiles, using [the same class increments](../affine/price.md#weights-and-losses), even for special splits and omissions. Separately maximize the sum of the following additional units over the possible profiles. Add $16v$ for companions, since each of two omissions has at most four companions, each with two extra copies. The table gives the sizes in millions before normalization except for the final denominator k in units.

| Case | 50 or 55 | 65 | 85 | v | k |
|---|---:|---:|---:|---:|---:|
| I | 30 | 19 | 11 | 0 | 868260356 |
| II | 57 | 19 | 8 | 0 | 955660356 |
| III | 35 | 19 | 10 | 3 | 878860356 |
| IV | 62 | 16 | 10 | 5 | 1028660356 |

Divide every weight by k. Use the first five [earlier fees](../bridge/allowance.py) at share $438513772/k$. Pay the rest at $P(0)$ with the [same unit increases](../affine/price.md#weights-and-losses) on the other images, including all 102 for the initial nonnegative estimate. Compute the maximum positive increases for ordinary splits and then for the special half prices over these payments. Allow the full direct Fourier cost on 72 responses and each of the 30 later images.

For the extra copies use [the companion calculation](../coverage/partners.md#the-companions) at weight $v/k$ per copy before enlarging to the whole windows in the bound. In both cases the companion response images have local deficit zero and exponents 143 and 14. The block 15 allowance at exponent 95 there is conservative. The supplement includes all extra window losses. The scale $\alpha$ is already inside the polynomial test, so all resulting fees enter in full.

The [log](payments.log) lists in order the earlier payments, the new direct payments including unused weight, ordinary splits, special increases, direct response and later Fourier allowances, exclusions and companions. Add the exact fractions and round up once. Use the same reached response fee at $\ell$ including all earlier losses. Apply [the final bound](README.md), with the additional $2307/10^9$ outside the proposal multiplier.
