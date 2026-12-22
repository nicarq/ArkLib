# Response cost with tail rank preservation

Fix any admitted request and ordinary query before drawing the [honest shared tape](../../historymass/README.md#experiment). The direct proof is still 73,231 bytes. Use **A** from [the projection argument](../basis/projections.md). In both degree-1,024 fields the $1024\times2560$ root digit matrix M preserves its rank on columns $[1408,2560)$, and the sum of its rank deficits from 1,024 is at most 47.

Under this one condition the [original reached charge](../law.md) and the joint L3 exhaustion probability obey
$$
  10^9\mathbb E[1_{R_2}D]\le46657,\qquad
  \Pr[H_3]\le0.003751499 .
$$
The second inequality uses [the separate group conversion](../../repairclass/README.md) at the same hypotheses. There is no rank test on pairs of early response rows or requirement of 44 independent labels in a column. Some response rows can vanish. The result leaves unrestricted requests outside A open.

## Choosing the early rows

A passing L0 response has six short slots for column c at positions $6c,\ldots,6c+5$ in the row-major S1 array of width 256. The 27 rows 33–59 fill exactly the tail in A. Each contains at least 42 complete columns. The higher rank is at least 1,001 so at most $1152-1001=151$ tail columns vanish. At most three rows can lack a complete active column. Choose 24 rows and one complete active column in each using only M. By [the L0 unit and stride argument](../../fifteen/argument.md#root-conditions-that-suffice) the joint raw mass of a pass and a zero chosen row is at most $2^{-128}$ per row. Pay $2^{-120}$ once, covering even $27(251/250)2^{-128}$.

For the middle plane of column j take $v=171(j-1)\bmod512$ and each of $w=v,v+512$. The T1 address in block b is $1024b+w-15808=128r+t$, $0\le t<128$. The selected rows encountered by this channel have one residue modulo eight. The two residues differ by four. The counts in all eight residues come from
$$
 (3,4,4,4,3,3,3,3)
$$
by subtracting three units in any positions, with repetition. The [enumeration](charge.py) verifies the placements for every j, using one of 120 count vectors **common to all columns**. A selected row has a nonzero short unit. Apply the [late projection](../basis/projections.md#where-the-projection-is-used) jointly with just **one** such row each time. The other selected rows need not be independent of it.

## Keeping the reached measure

Use the [first-passing comparison](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). One can reserve all prospective L0 masks before the setup, since their coefficient test is determined by M. A mask value c with one-draw mass $q_c$ is used on its passing branch with mass
$$
 w_c=q_c1_{\rm pass}(c)\sum_{i=0}^{4095}(1-p_0)^i ,
$$
where $p_0$ is the one-draw pass probability. These weights sum to at most one and $w_c\le(251/250)q_c$. In this upper experiment fix c and any independent coins required by the early rows. Keep the original setup law and fresh later coins, with the same value every time an address is used. For nonnegative raw comparisons at fixed c the remaining L1 transfer is below $251/250$. For a joint earlier exception use the combined transfer, also below $251/250$. Drop unrelated stops on these nonnegative upper tests. Never divide by the probability that a prefix was reached.

Use [the 39 image groups](../../repairclass/comparison.md) with [both cases for block 15](../../repairclass/opening.md). In particular the block-15 test uses the actual first five S1 rows at fixed c, including the case where all vanish. Block 29 gives ten whole singletons. For each comparison the loss is counted at its original weight. The other factors can be arbitrarily dependent. Keep $\tau=201/200$ for the digit-grid comparisons, including selection. These density and activity costs are checked in [observations.py](../basis/observations.py).

## Price before integration

Use [the pooled inequality](../spread/proof.md#pricing-a-reached-prefix), including the actual cap and the zero branch of the multiplier. Write $S=512\cdot10^9$, $\alpha=3/5$, $\beta=37/25000$, $\gamma=200/199$, $g=S-\alpha\cdot509958579976$. The proposal uses one raw set of masks and one point. For nonnegative $s'_j,z_j$, if its mean cost at the prefix is at most $\sum_j W_j(s'_j+\beta z_j)$ then
$$
 D\le \frac{\gamma m(x_D)}g
        \sum_j W_j\left(s'_j+\beta(z_j-1)_+\right). \tag{1}
$$
This is [ImageSpread.price](../pool/modules/ImageSpread.lean), taking rational upper approximations for real inputs. By subadditivity use one positive excess per column outside 96–111 and one for each block of eight within that interval. Bound the binary contribution by 224 where present before averaging the point.

Use [the original carried comparison](../../carriedcost/README.md#high-center-and-fluctuations) and [the centered pairs](../../fiveactive/moments.md#the-two-centered-pairs). Let X be the low deviation centered at 9632, $Y_1,Y_2$ the carried middle deviations centered at 4816 each. Let $X_H,Y_H$ be the low and middle pair deviations on the high plane, centered at 9632 each. Indeed the deterministic term together with $X_H$ uses $9856+(L_H-9632)=L_H+224$, which covers the actual low high-plane pair directly. Write $Z,J$ for the full off-diagonal and centered diagonal quadratic terms of [the edge calculation](../edge/README.md), U for input energy. Put
$$
 T=X+Y_1+Y_2+Z+J+\frac5{4096}(16Y_H+X_H),
 \qquad h=\frac{6405}{32}+\frac{2267}{2150400}U.
$$
On passing masks the six response cells have energy $N_j\le19264+h+T$. Extend all digits by residues on failures. Let O be the opening energy minus 4816 when present, zero when absent. On a structurally zero opening replace the actual negative deviation by zero in upper comparisons.

## A sixth power for ordinary columns

In band i with $m_i$ images use the actual image sum $s_j$ and $e=\lfloor s_j/m_i\rfloor$. As in [the convex guide](../spread/proof.md#prices-outside-the-two-blocks),
$$
 w=m_i(p_i(e)-1)\le W_j,\qquad
 s=19264+4816\,1_{i<2}+224\,1_{i\in\{1,2\}}+m_i(e+1)-1.
$$
Use $B_i(h,e)=a_i-(b_i h+d_i e)/1000$ with the following parameters.

| i | $m_i$ | a | b | d |
|---:|---:|---:|---:|---:|
| 0 | 5 | 3434 | 521 | 95 |
| 1 | 4 | 3562 | 494 | 100 |
| 2 | 5 | 3388 | 506 | 108 |
| 3 | 5 | 3395 | 506 | 109 |

The budgets are positive throughout $200\le h\le1557$ and $0\le e\le14336$. At tariff level l with $C_l>3w/5$ set $k=50l-49-s$. On an actual pass reaching this level, $k\le H_j+(L_j-9632)+(M_j-9632)+O\le76272$ by the caps $28672,19040,19040,9520$. Here $L_j,M_j,H_j$ are the actual three pair energies. [tariff.py](tariff.py) checks all 76,773,101 such candidate jumps at all integer e, including the first jump to the top tariff. Each has $k>1557$ and
$$
 5000(5C_l-3w) B_i(h,e)^6 \le 37w(k-h)^6
$$
at heights 200 and 1557. Taking nonnegative sixth roots gives an affine inequality and hence the same comparison at every intermediate height. [HeightPrice.price](../pool/modules/HeightPrice.lean) proves the positive-part implication directly over rationals by comparing with the smaller endpoint ratio. On the positive excess branch $T+O\ge k-h$. Since $w\le W_j$, extending the nonnegative sixth power over all proposals gives (1) with
$$
 s'_j=0,\qquad z_j=\left(\frac{\|T+O\|_6}{B_i(h,e)}\right)^6 .
$$
All norms at the prefix are on the same raw mask and point space. No restriction to typical image energies enters this estimate.

## Two blocks of opening columns

Use [the four-word calculation](../spread/proof.md#two-opening-blocks) on each of 96–103 and 104–111. The [new table](two_blocks.log) uses shift 350 and scale 1675 instead of 620 and 1500. With the same caps C and count $k_b$ as there, the envelope at bin v is
$$
 10^6 q_{C,k_b}(v) \le \delta(C,k_b)+
 1480\left(\frac{(50v-49-19264-350)_+}{1675}\right)^4.
$$
Use $(T+h-350)_+\le |T+200|+(h-550)_+$ and Minkowski. This gives (1) with
$$
 s'_j=10^{-6}\delta(C,k_b),\qquad
 z_j=\left(\frac{\|T+200\|_4+(h-550)_+}{1675}\right)^4.
$$

The four image layers of one block belong to source blocks 4, 11, 17 and 23. Blocks 4 and 11 have a low L1 cell by [the low comparison](../basis/cells.md#one-low-cell). Block 23 has a late half, and block 17 has a live early half or is structurally zero at fixed c. Charge accidental zeros within the activity allowance. Thus there are t active layers, with $t=3$ or 4 determined before setup. Take the means $X',Y'$ of one image and of the other seven positions respectively over these t layers. Equation (4) of [the spread calculation](../spread/proof.md#an-eight-column-spread-estimate) applies to these means by averaging over just the t layers. The physical means are $X=tX'/4$, $Y=tY'/4$. Use $X\le X'$ for the upper tail. On $Y'\ge3901$ and $X'-Y'\le d_k$, setting $u=\lfloor Y\rfloor$ gives
$$
 u\ge\lfloor3901t/4\rfloor,\qquad \lfloor X\rfloor\le u+\lceil td_k/4\rceil.
$$
The same integer price comparison for $t=3$ is checked for $k=2,\ldots,7$ in `surcharge`. For $k=8$ the tail bound is one. Apply the positive mixed increments of the fee table on the smaller of the two corresponding tail masses, exactly as in [the spread integral](../spread/proof.md#integrating-the-charge).

## Mean bounds on arbitrary events

For a prefix event of mass p, take all raw mask moments first. Extend the upper estimates by zero outside the retained measure. Use [the one-channel calculation](paired.md) to obtain $r_d$ for $X+2Y_i$, $y_d$ for $2Y_i$, and $\ell_d$ for the low-only pair. These are event-mean bounds for **nonnegative envelopes of signed moments**. Each side takes its own count n of selected rows.

For an ordinary opening use [the projection estimates](../basis/projections.md#ordinary-openings-and-the-dense-e1-charge) and [the scalar moment bounds](../../pairedlanes/pricing.md) with $N=157353$. At fixed prefix, after the binary cap the point is independent of all masks. Its centered opening satisfies
$$
 |\mathbb E O|\le.001,\quad \mathbb E O^2\le N,\quad
 0\le\mathbb E O^3\le4300000,\quad \mathbb E O^4\le3N^2,\quad |O|\le9520 .
$$
For the cubic lower sign, the independent-grid contribution is $(32+96\cdot8)5151$. Each raw scalar moment of degree r differs by at most $198(42.5)^r/q$. Products with distinct factors differ by at most $3\cdot198(42.5)^3/q$ at total degree three by telescoping. Multiplying by $224^3$ and adding the projection error $9(224\cdot1200)^3/q^4$ preserves positivity. A replaced zero block has third moment zero.

Expand the sixth power of $X+2Y_i+O$. The terms linear and quintic in O use absolute moments of the other factor by Hölder and Jensen. In the cubic term multiply the nonnegative upper envelope of the signed third moment by 4300000 before taking the event mean. The resulting bound is
$$
 r_6+.006r_6^{5/6}+15Nr_4+20\cdot4300000r_3+
 45N^2r_2+18\cdot9520 N^2\sqrt{r_2}+3\cdot9520^2N^2 .
$$
Without an opening use $r_6$. On the two special blocks use $\sum_{d=0}^4\binom4d200^{4-d}r_d$. Take the relevant root separately for each side. The average of the two roots bounds the mean prefix norm of the common low, middle and opening term, by the triangle inequality at the prefix and Jensen on the event. The same argument applies with the constant shift. The powers in the carry cost use the high-plane $y_d,\ell_d$ with zero early rows.

For the full high quadratic take the ten late high cells in blocks 24–28 jointly and denote their energy and spectral maximum mean bounds by w and z. Use `new_cells(p,10)`. For the other 50 cells use [the marginal table](../../fullcost/price.py) with `shape` plus 16 T1 cells. Replace the eight L1 middle entries together by [their joint resource upper bound](../basis/cells.md#eight-carried-middle-cells). Allow an incomplete E1 comparison on one residue or on residues 1 and 13 together by [the defect count](../basis/projections.md#ordinary-openings-and-the-dense-e1-charge). Use the full cap for each affected entry. Let u and r sum the other 50 energy and spectral norm bounds. Take $p\wedge1/8$ for these resource estimates only. Spectral subadditivity and Cauchy give the [whole-form bound](../../sparsecost/pricing.md#high-center-and-fluctuations) on its mean scale
$$
 a=\frac{601}{4300800}(r+\sqrt{wz}),\qquad
 \overline{h-h_0}=\frac{2267}{2150400}(u+w),\qquad h_0=6405/32 .
$$
By [the edge estimates](../edge/README.md), add to the average of the two roots
$$
 \eta_d a+j_d+\frac5{4096}
    (16y_d^{1/d}+\ell_d^{1/d}),\qquad
 (\eta_6,j_6)=(2.48456,2.90403),\quad(\eta_4,j_4)=(1.69771,2.43396).
$$
No part of the high quadratic is fixed in the signed mask calculation. The deterministic norm cap follows from
$$
 38080+2.48456\cdot(601/4300800)\cdot60\cdot103000+
 2.90403+9520+(85/4096)19040<51000 .
$$
The same cap covers the shifted norm since 200 is smaller than 9520. The height lies in the tariff interval even at $U=60\cdot14336$.

## Sorted integral and losses

Use [the initial-integral comparison](../../signed/README.md#combining-dependent-prices) and the 481 prefix masses of [the earlier implementation](../../jointcost/pair.py). Construct decreasing majorants of the norm and height by `tops` from the preceding event means. For the original multiplier take the capped upper reciprocal from [the centered price moments](../../signed/credit.md), `norms(0,True)`. For $W_j$ use the sum of whole-cell prices with one marginal bound per cell. For e use the exact arithmetic average before flooring, dominated in upper integrals by the one-cell grid energy at density $\tau$. Each image law is applied separately. A structurally zero group uses zero upper centered deviation for the multiplier and can use the same nonnegative upper price and energy lists as a live group.

For ordinary columns the product in (1) is increasing, separately convex and supermodular in the nonnegative factors. Indeed the inverse sixth power of a positive affine decreasing budget has nonnegative first, second and mixed derivatives. Multiplying by the sixth power of the norm preserves those signs. Taking the positive part above one preserves increasing differences, as does multiplying by the two nonnegative prices. The same argument applies to the fourth power of the shifted positive sum. Therefore all the lists may be aligned using upper integrals. In particular the event means are never treated as pointwise quantiles.

The discarded mass budget is
$$
 636\cdot10^{-12}+2^{-39}+2^{-48}+2^{-120}
      +(\sigma_{24}/.8)^{24}.
$$
This includes $427\cdot10^{-12}$ for the ordinary openings, $5\cdot10^{-12}$ for images, $204\cdot10^{-12}$ for the two blocks' common point exception, the inherited rank allowance, [the activity and projection losses](../basis/observations.log), the L0 loss and the earlier direct guard tail. Keep the legacy four-split direct norm as a conservative upper bound on the whole-group norm. The D multiplier itself always uses the original three branches. Charge each lost unit at $5\gamma S/g$.

[charge.py](charge.py) maximizes over the 120 count vectors and the possible defective residues. [The log](charge.log) gives the maximizing vector $(3,4,4,4,0,3,3,3)$. Before the single final ceiling the individual ceilings are 37,316 for the regular terms, 4,986 for the defective entries, 4,349 for the two blocks' surcharge and 8 for discarded mass. The unrounded total gives **46,657 ppb**. [verify.py](verify.py) scans the levels in reverse, uses a sparse convolution for the opening fees, enumerates all four-shift omissions, checks the new kernel by directed Taylor estimates and reconstructs the observed columns in forward order. [Its log](verify.log) records the coverage. The probability comparisons above are written arguments. The checked finite implications and the exact arithmetic do not constitute a Lean verification of the complete sampler.
