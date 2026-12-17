# Bounding L3 rejection before observing all second-fold images

[Results and limitations](README.md) · [Akita, Theorem 10.9](../refs/akita.pdf#page=73) · [The exposure used earlier](../pivots/selection.md)

## 1. The quantity

Use the [30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94), direct setup and unfiltered coefficient checks. Assume legal inputs and ordinary points independent of the ideal tape, uniform independent field words at distinct setup addresses, and independent unfiltered proposal masks at fresh oracle addresses. Use one copy of the word at an address every time it is read. Pre-sample coins for the early stages. Only condition on events measurable with respect to the exposed variables. In particular, any extra earlier abort depending on hidden setup directions may be dropped for a joint upper bound. Conditioning on surviving it would need a separate argument.

Fix an exterior observation $z$. Let $W$ be the still random physical input to L3. Let $p(W)$ be its one-draw failure probability for the [coefficient predicate](../law/response.hpp#L109), with one mask per row reused at every position. On a reached class, conditional independence across attempts gives the cost
$$
R_N(z)=\mathbb E[p(W)^N\mid z].
$$
If a reach indicator was dropped, this bounds the joint cost on that class before division by any reach probability. We can use any $1\le k\le N$ in place of $N$ for an upper bound. [reachedRetries](Reference.lean) checks the monotone step. One bad history occurring with probability $10^{-3}$ and perfect success elsewhere would contribute $10^{-3}$ even after 4,096 attempts. Taking the power after averaging would miss that contribution.

## 2. Bounding the cost for every compression pair

Number small slots from zero. The [physical replay](profiles.cpp) reconstructs $S_3$ with six rows of $Z_2$ digits, 240 small slots of $E_2$, then 2,400 of $T_2$, followed by the compression spans. The last row is padded with zeros after column 271. Before [packing](../law/prefix.hpp#L32) a compression digit is either 0 or $-1$. Each packing cell has 32 single coordinates and 48 pairs. A pair maps $(x,y)$ to $(x+y,y-x)$ up to order, costing $2(x^2+y^2)$. Therefore the cell costs at most $32+48\cdot4=224$ in unweighted squared norm. [pairEnergy and bitEnergy](Reference.lean) check this identity and bound.

**Replace** row 11, columns 80–143 and 208–239, by 224 each. Both are fed by B2. Keep the actual two D2 spans, which are fixed under the exposure. This upper bound holds for the real pair and for every replacement pair. The matrix of B2 may depend on the very setup variables we integrate out. No statistical-distance term is needed for this rejection observable. The argument does not transfer other observables of the selected witness.

Write $e_j$ for the new sum of squared norms at a column over all twelve rows. For any fixed input, the [scalar comparison](../joint/admission.md) bounds rejection by a union over 128 coefficients and 512 columns. With $S=512\cdot10^9$, use integer prices
$$
 C(e)=\min(S,\lceil 10^9\,{\rm raw}(250\lceil e/250\rceil)\rceil),
 \qquad p(W)\le \min(1,\sum_j C(e_j)/S).
$$
The [raw bound](../joint/admission.py) is $65536$ times a two-sided scalar bound using the first $2^{98}$ colex supports, independent signs and thresholds $496,529$. All input magnitudes are at most 16. Its binomial activation parameter increases with energy and the averaged hinge is nondecreasing. At the first saturated grid point use the trivial bound above it. A saturated column alone makes the sum at least one, so individual saturation at $S$ is safe. Saturating at $10^9$ would not be justified. [prices.py](prices.py) regenerates all prices and verifies the overlapping grid against the old table.

## 3. A way to expose less setup for any root

After exposing the earlier products, identify full big slots whose contents may still vary independently without changing those products, the response and partials of $S_2$, the early coins, or the D2 output. A big slot has 2,048 field words or 16 small slots. For a conservative direct test, first expose A0, B0, D0 and compression reads with possibly nonzero multipliers. Once $S_1$ is fixed, expose its nonzero A1 columns, including those needed for the ordinary response product, and B1 and D1 intervals for its active rows. Include the first 32 big slots for compression and D2. This order matters. The decision to expose a later slot uses only information already obtained. The [implementation](profiles.cpp) overestimates these intervals using the six-block support, or uses the supplied scattered support and actual $S_1$ rows.

Call $T_2[b,a]$ available when at least one nonzero $S_2[b,j]$ has $64a+\lfloor j/16\rfloor$ still free. Every unavailable image is then fixed. A nonzero multiplier of magnitude at most 16 in $R_{128}$ is a unit by the [two-factor argument](../pivots/argument.md#1-which-units-are-available). Thus an available image is uniform. Multiple images at the same $a$ may even coincide.

A useful restriction of the layout gives joint uniformity **within each band of 16 consecutive columns**. For $u=10b+a$ the eight digits occupy slots $3312+8u+d$ for $0\le d<8$. The band index is $(207+\lfloor u/2\rfloor)\bmod32$. If two image indices give this same band and the same output $a$, they agree modulo 64 and 10, hence modulo 320. Both indices lie in $[0,299]$. They must agree. Consequently each band involves at most ten distinct output rows, and each half-band at most five. The free coordinates of different output rows are disjoint. Holding other free coordinates fixed **for this band only**, translation by an invertible multiplier gives independent uniform images within the band. [sameBand, distinctOutputs](Reference.lean) and [bandUniform](Pairs.lean) check the key implications. Conditioning on the other bands would invalidate this step.

If there are no free directions use the same formula with all images fixed. The criterion covers arbitrary supports and arbitrary rank in this sense. Its numerical answer can be one.

## 4. A second exposure for full support

Let $X_{b,t}$ be an entire 2,048-coefficient root position. Here is one sufficient family. Allow arbitrary field values depending on $b\bmod 8$ and $t\bmod 88$ and the coefficient index. This allows $8\cdot88\cdot2048=1,441,792$ free field parameters and every one of the $2^{30}$ entries may be nonzero. The root rows can have low rank.

For each $256\le h<640$, expose only the sum of setup slots $U_h+U_{h+440}$. Freeze all other slots outside the pairs. The sets of left and right slots are disjoint. Conditional on the sums, the 384 left slots remain independent uniform vectors. [conditionalUniform](Pairs.lean) supplies the bijection. To prove that this exposure is legal, add any vector to the left slot and subtract it from the right.

* A0 uses five base-128 digits per position. The offset $440=5\cdot88$ preserves the digit and moves the position by 88. Their multipliers match for each block, so every inner image is unchanged. The response multiplier at these two addresses also matches, for any L0 masks. This preserves the unreduced product used for the quotient.
* B0 uses 88 small 256-word multipliers per block in each 128-block slice. The subslot displacement $8\cdot440=40\cdot88$ moves the block index inside a slice by 40. Both indices remain in that slice and have equal root data. Their unchanged inner images and the corresponding digit multipliers agree.
* D0 uses eleven 256-word subslots per block. The displacement moves a block by 320, preserving the evaluation polynomial. Both remain below block 1,024. These B0 and D0 equalities hold before reducing the products.
* The root consistency polynomial and compression inputs are fixed. Compression reads at the lower levels, A1, B1, D1 and D2 use only slots below 256. Thus $S_2,Z_2,E_2$ are all unchanged. B2 itself need not stay fixed.

[slotBounds, outerIndex, openingIndex and repeatedMultiplier](Pairs.lean) check address arithmetic and cancellation. This gives six available A2 outputs per nonzero row, without any rank premise. If both projections of the $30\times1024$ matrix $S_2$ have rank 30, the images for all six outputs are jointly independent. Indeed each projection then has a right inverse, the two component solutions combine by CRT, and the six matrix rows use disjoint free blocks. This stronger conclusion requires checking the rank at the observation. It does not follow from the root symmetry.

[profiles.cpp](profiles.cpp) evaluates three members with period one in the position, saves minors and repeats all three folds after changing each of 786,432 paired coordinates. It checks that the earlier witnesses and products agree, while [report.py](report.py) verifies that the visible energy after removing available images agrees and that retaining one changed image breaks this equality. [minors.py](minors.py) independently checks both projected minors with integer polynomial multiplication and elimination without division, including singular controls. No assumption on the frequency of full rank is made.

## 5. Cost of the hidden digits

Let $n_j$ be the number of available physical cells at position $j$ and $c_j$ the fixed cost after removing them and applying the B2 bound. For $m$ independent uniform ring images, the balanced eight-digit encoding injects $128m$ independent field words into their grid of radix-16 digits. For any nonnegative function of the whole grid its expectation under the true law is at most its grid expectation times
$$
 D_m=(2^{32}/q)^{128m}\le q/(q-99\cdot128m),\qquad q=2^{32}-99 .
$$
This follows from $(1+x)^{-r}\ge (1-x)^r\ge1-rx$ at $x=99/q$. Pay the density once per group of independent **whole images**. Digits from the same field word need not be independent in the original law.

On the dominating grid all digit variables are independent. Write $A(t)=\sum_{x=-8}^7 t^{x^2}$, $B(t)=A(t^2)$. The added energy in a column with $n$ cells has counting polynomial $A^{32n}B^{96n}$, of mass $2^{512n}$ and mean $4816n$. The exact recurrence uses $ABF'=n(32A'B+96AB')F$. The test checks nonnegative integer divisions, total mass, mean and variance at every used $n$, plus one independent expansion by integer polynomial packing.

For independent column prices, start with powers of the sum of fixed prices and append a random price $V$ by
$$
 M'_k = \left\lceil\sum_{j=0}^k {k\choose j}M_{k-j}\mathbb E[V^j]\right\rceil.
$$
All errors round upward. [convolve](Product.lean) checks the underlying identity. For a jointly uniform group covering all hidden digits, use $D_m M_{32}/S^{32}$. For a band $g$, let $A_g$ be its sum of prices. Calculate $t_g=\lceil(D_{m_g}M_{32,g})^{1/32}\rceil$ by integer roots. Then [sumBound](Reference.lean) gives
$$
 R_{32}(z)\le \min(1,(\sum_g t_g/S)^{32}).
$$
This is the finite weighted Jensen proof of Minkowski. It permits arbitrary dependence **between** bands. For the single-column comparison charge one field-word factor per image present in that column, including all eight digit planes of its words in the density calculation.

To obtain the [uniform test](thresholds.tsv), assume every $c_j+4816n_j\le H$. In a half-band the eight counts are equal. Use $H-4816n$ for each fixed cost by monotonicity. Evaluate the moments for all six counts 0 through 5, combine every pair of half-bands by the binomial identity and take the worst. Multiplying the two half-band densities is valid since they use disjoint independent images. No distribution of counts or exterior costs enters this test.

## 6. Longer searches

For $0\le p\le1$ and $p\le\sum_j x_j$ with nonnegative prices $x_j=C(e_j)/S$, Bernoulli's inequality gives
$$
 p^k \le ((15+p)/16)^{16k}
 \le (15/16)^{16k}\prod_j(1+x_j/15)^{16k}.
$$
[longRetries](Product.lean) verifies both steps. [long.py](long.py) integrates the factors on the independent grid when justified by the windows or by the two full-rank minors. All powers and products round upward on a $2^{-96}$ grid. Multiply by the whole-group density once. The result for $k\le4096$ also bounds the full exhaustion cost, even when the computed estimate gets worse with $k$.

For [the rank-free version](holder.py), charge the price tail above the last included cell by $512(1001/1000)2^{-96}$. Each column's discarded grid probability is at most $2^{-96}$ and $D_m<1001/1000$ for each band. On the retained event write the product as 32 band products, each including its own indicators. Hölder bounds the expectation by the product of their $L^{32}$ norms. These require the same computation inside each band with $32k$ in place of $k$. Use the exact integer power-of-two bound on this product before taking the 32nd root and adding the discarded mass. This step uses no rank test.

All estimates above concern the coefficient-only test. The schedule-specific scalar domination, witness mapping, independence assumptions, finite-field identifications, upper-rounding implementation and Hölder application are mathematical arguments and executable checks outside the 17 Lean declarations. No proof here supplies the distribution of the exterior costs for arbitrary roots.

## 7. Transferring the selected score

Take $L=R=P=E=1$ in [the corrected six-block family](../pivots/README.md). Let $J$ be the conjunction of the allowed reached event, the 26-window certificate and the exterior test $D_{26} M_{13}/S^{13}\le 2^{-52}$ for the joint profile. Any variation in the windows used for the 19 high images preserves the earlier observations and every image outside the 26. After the B2 allowance the test no longer sees any of the 26 image values or the pair. Thus its indicator is measurable with the outside data in [the compression comparison](../pivots/selection.md#2-why-we-can-reveal-some-digits). Use the joint profile, not the separately calculated 16-column band profile. The test can depend on the outside matrix, which is integrated under its original law.

Let $F_{t,r}$ be the $r$-th power of the selected normalized raw score for a first hit before $t$, with zero if no hit. The [normalization and pass expansion](../pivots/selection.md#5-raw-energy-and-selection-together) put the score in $[0,1]$ and bound the prefix discrepancy by $(2^{13}-1)2^{r-64}$ after multiplication by the common outside indicator. The change from 13 to 4,096 proposals is nonnegative on each side and bounded by the corresponding no-hit probability at 13. Section 2 bounds each of those probabilities on $J$, including for the real pair. Averaging over the exterior leaves each tail between zero and $2^{-52}$. The difference therefore costs at most $2^{-52}$ once.

For $r=1,2$, writing $\mathbb E'$ for the experiment with the independent pair,
$$
 \left|\mathbb E[{\bf1}_J F_{4096,r}]-\mathbb E'[{\bf1}_J F_{4096,r}]\right|
 \le (2^{13}-1)2^{r-64}+2^{-52}<2^{r-50}.
$$
[Prefix and tail arithmetic](Transfer.lean) assumes the bounds on both nonnegative tails and the prefix error. The [numerical check](transfer.py) recomputes the exterior test on both supplied profiles. The estimate is joint on the original draw space. The mass of the complement of $J$ and the reference energy itself are separate quantities. This comparison alone does not control L4 exhaustion.
