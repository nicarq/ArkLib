# Three upper bits for response blocks 6–9

Use [the joint test](../jointten/response.md#one-character-on-all-ten-images) at deletion loss at most three. Test all ten targets in one block together. Fix the same observations, keeping local passage. The paired intersection still has two disjoint shifts. The two caps are $3072/k+\beta_b$ with $k=1,2$ and $\beta_b=3832,2813,2686,2686$ respectively.

Choose [disjoint starts](../fewrows/frequencies.md#disjoint-choices-of-starting-slot) at the following lengths. They provide h active rows with up to 23 missing native labels. Each window in each selected row is part of just one active native label. Freeze the other masks. In the single-row moment below all $16L$ lanes come from the digit stream of **one** marginally uniform product.

| Blocks | k | Length L | Masks h | Moment index j | Combined upper bound |
|---|---:|---:|---:|---:|---:|
| 6–9 | 1 | 6 | 17 | 5 | $2^{-15}$ |
| 6 | 2 | 10 | 5 | 1 | $2^{-34}$ |
| 7–9 | 2 | 9 | 8 | 3 | $2^{-7}$ |

## Projection error

Use [two divisors of the same integer minors](../pairgrid/projection.md#two-divisors) with $N=2048L$, width $128h+1$ modulo 16 and the new field cap. Let D be the resulting rank-c orthogonal projector killing every hit vector of low digits l and the constant. The calculation tests the strict determinant inequality with integers. Set
$$
       y_i=(2l_i+1-(2(l_i\bmod 2)-1))/\sqrt{84}.
$$
A hit gives $\|Dy\|^2\le N/84$. On independent uniform digits y takes eight levels in runs of two, with the law of three independent signs weighted by $(2,4,8)/\sqrt{84}$. The sum of fourth powers of the weights is $13/21$. Use the same even-moment recursion with $d=\lceil c-13c^2/(21N)\rceil$ and the multiplier $(1-N/(84c))^{-2j}$. Every function of one coordinate of y has zero Fourier coefficient at 8. There are only 14 nonzero taps per site.

As in [the highest support calculation](../fewrows/frequencies.md#the-highest-support-size), the test is $(y^\intercal D y/c-1)^{2j}$ times this multiplier. At support size $m=4j$ the absolute weights are products of
$$
   |\widehat y(r)|=1/(\sqrt{84}\sin(\pi r/16)),\qquad 1\le r<16,\quad r\ne8.
$$
Take one circular difference, with the eight equal jumps corrected by $-32/\sqrt{84}$ at one position. Split the taps into 8 odd, 4 twice odd, and 2 four times odd. The sums x of weights on these classes are bounded by 1.9963, .8065 and .3087. By [MixedLane.weight](../pool/modules/MixedLane.lean),
$$
   (x_1+x_2+x_3)\max(x_1/8,x_2/4,x_3/2)\le .777 .
$$
These classes determine the binary valuation in each lane. On this largest support apply [weighted Cauchy](../pool/modules/SparseTaps.lean) within each support, then sum the weights at each fixed class pattern. Each upper bound below is unchanged on a pattern. The total is bounded by $.777^m$ times its unweighted bound there. This works for each candidate before taking minima of sums on bins.

## A lane in the complete grid

Use [the earlier Fourier expansion](../pairgrid/spectrum.md) with orders $K=16,8,4$. Independence of the h masks and Hölder on U bound the expected squared modulus by the geometric mean of h one-row $2h$ moments. Each row uses one uniform native product. Its density relative to the complete grid is at most $\rho=(2^{32}/q)^{2048}$. The grid gives independent uniform lower digits in $[-4,3]$ and a top digit uniform on four consecutive values given the lower digits of that word. It is contained in $[-2,2]$.

Use the [coset estimate](../dependent/powers.md#two-products-for-the-actual-mask) $U_K$ on the 127 visible mask positions. In an order-K lane the primitive multiplier has binary valuation v. On the full 128 coordinates its image contains all doubles. The index on the visible coordinates is $d_v=2^{(v-1)_+}$, as in [the lane calculation](../pairgrid/spectrum.md#lane-orders). For a single row on the grid use the following bounds.

* Each lane uses **at most 32 distinct words**. Its eight consecutive layers of 256 entries touch at most two word groups, and each uses the same 16 word offsets. At most 16 of its 128 digit sites are tops. Replace outside tops sharing its words by independent uniform digits on $[-2,2]$. There are at most 32 of them. The original nonnegative moment is bounded by $(5/4)^{32}<2^{11}$ times the enlarged one.
* At order 16 the [single-lane injectivity bound](../pairgrid/spectrum.md#two-pointwise-bounds) gives $U_{16}2^{144+11}$. With only order-16 lanes select one at the last active slot to avoid any enlargement outside it. No later top of its lower digits is used by another lane there, so $U_{16}2^{144}$ suffices.
* At order 8 replace the tops in the lane itself by independent digits on $[-4,3]$ at cost at most $2^{16}$. The lane is now uniform modulo eight and gives $U_8\,2^{27}d_v$. At order 4 its top digits are already uniform modulo four independently of the lower digits. Use $U_4\,2^{11}d_v$, dropping $2^{11}$ if every active lane has order four. In that case every top is used only modulo four.
* For t lanes of one order use the geometric mean of their indices in either indexed estimate, since the minimum index suffices. Also use the [product bound on the original grid](../pairgrid/spectrum.md#two-pointwise-bounds) with that geometric mean and factor
$$
 \left(\sum_{j=0}^{K-1} W_{16j/K}^t\right)^{112}
 \max\left(\sum_{j=0}^{K-1} W_{16j/K}^t,\sum_{j=0}^{K-1} V_{16j/K}^t\right)^{16}
$$
in addition to $U_K$. The proof uses the nonnegative Fourier coefficients of the even mask power. Their mass per residue modulo K is bounded by $U_K$, and the ignored digit factors cost at most one. This includes $K=4$ without changing the one-word inequalities.

## Two different orders

Suppose there is an order-16 lane and at least one lane of smaller order. Use an order-16 lane of minimum valuation v among those lanes and a second lane of order four if possible, otherwise eight. Enlarge the outside tops sharing either lane as above at cost below $2^{21}$. Enlarge the first lane's tops to eight choices. Do the same on the second if it has order eight. For order four keep that lane modulo four. These changes cost $2^{16}$ and, only in the order-eight case, a further $2^{16}$. The resulting first input is uniform modulo eight on all coordinates and independent of the second input and the outside values used by the phase.

On $\mathbb Z/16$ coordinates the second contribution is uniform on a subgroup containing every vector with coordinates multiples of eight. Indeed the primitive image contains all doubles at its own order. Multiplication by 4 or 2 for the respective embeddings is enough. Changing the lift of the first lane from modulo eight to modulo sixteen therefore translates the second contribution within this subgroup. Averaging over all lifts gives exactly the same mean by [MixedLane.subgroup](../pool/modules/MixedLane.lean). This step uses an auxiliary uniform digit comparison, leaving the support sampler intact.

Now the first contribution is uniform on its full image, yielding $U_{16}d_v$. Including the enlargements gives $U_{16}2^{37}d_v$ with order four present, or $U_{16}2^{53}d_v$ otherwise. Bin by $v\in[a,a+8)$, using $d_v\le2^{a+6}$. Take the smaller of this price and the single-lane $U_{16}2^{155}$ in each bin.

## One order only

When all t lanes have order sixteen a further estimate enlarges every visible top to an independent digit on five values. This costs at most $(5/4)^{16t}$. The lower and upper digits are independent under this comparison. Write
$$
 D_n(r)=\left|\frac1n\sum_{i=0}^{n-1}\exp(2\pi\mathrm i ri/16)\right|,\qquad
 A_n=\sum_{r=0}^{15}D_n(r)^t .
$$
Apply the [product estimate](../pairgrid/spectrum.md#two-pointwise-bounds) with $D_8,D_5$ in place of W,V. The factor in addition to $U_{16}$ and the geometric mean of the indices is
$$
             (5/4)^{16t} A_8^{112}\max(A_8,A_5)^{16}.
$$
The [rational calculation](third_spectrum.py) uses the geometric sum ratio of absolute sines divided by n, with exact zeros and unit value at zero. It bounds $\pi$ by Machin's formula, reduces to the first quadrant and uses alternating series through degrees 11 and 13, allowing $10^{-7}$ for the angle displacement.

## Counting and pricing

Use [the earlier recursion](../pairgrid/sparse_orders.py) with two excluded lifts in each active lane, 0 and 8 on the original alphabet. On a primitive lane of order K with j used taps and i odd taps after division, this leaves $(K/2)^i(K/2-2)^{j-i}$ lifts per choice of the odd and even sites. Choose disjoint sets of lanes of orders 16, 8 and 4. Convolve their counts, applying the separate pointwise bounds and the minimum-valuation split above. At total weight through n the unweighted count is checked against $\sum_{i=1}^n{2048L\choose i}14^i$.

For the upper sum T(n) the combined bound in the first table uses
$$
            \rho(T(m-1)+.777^m T(m)).
$$
The [computed numerators](third_spectrum.log) have denominator $2^{72}$. Use these bounds in the [projection estimate](../pairgrid/projection.md#a-test-with-restricted-frequencies) with the new d and projection error. The [resulting charges](price_windows.log) use [the same polynomial coefficients](../fewrows/few_prices.py) at the actual classes. The new weights at images 98 and 99 are $8/5$. As before the nonnegative tests may drop unrelated restrictions. These estimates are joint within a block. No product of prices across different blocks is used.
