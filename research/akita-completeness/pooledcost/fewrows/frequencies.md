# Paying for fewer active masks in blocks 6–9

Use [the joint test on ten targets](../jointten/response.md#one-character-on-all-ten-images) and [the physical observations](../pairgrid/rows.md). For each block b and character type $k=1,2$ the projected cap is still $P=2048/k+\beta_b$ with $\beta_b=3832,2813,2686,2686$ respectively. Type 1 has a target with both small factors active. Type 2 uses the paired projection. We change the rows used in the projector argument and how we sum the frequency bounds.

## Disjoint choices of starting slot

For a common interval of length L starting at j require the low digit planes of all its positions in b. In each of rows 65–108 test whether all L slots are from a single native label. The [enumeration](live_labels.log) finds $4(12-L)$ such rows for each start. Within each block and length take successive starts spaced by $12-L$ slots from the first allowed start. These sets of labels are disjoint. Indeed one label of length eleven cannot cover two of these windows, and rows are separated by 256 positions. For n such choices some start has at least $4(12-L)-\lfloor23/n\rfloor$ active rows.

Use the first sufficient start and precisely h active rows there, chosen from the input before any observations. The other masks shift the digits and may be frozen. Use [the minor and moment calculation](../pairgrid/projection.md) with the following parameters.

| Blocks | k | L | n | h | j in moment $2j$ | Upper bound on expected spectral sum |
|---|---:|---:|---:|---:|---:|---:|
| 6–9 | 1 | 6 | 3 | 17 | 5 | $2^{-7}$ |
| 6 | 2 | 10 | 7 | 5 | 2 | $2^{17}$ |
| 7–9 | 2 | 9 | 5 | 8 | 3 | $1$ |

The minor rank bound still uses $128h+1$ mask and affine coordinates modulo 16. The [calculation](few_prices.log) gives the minor size and projector rank c separately for each cap.

## The highest support size

Write $N=2048L$, let l be the low-digit vector and put
$$
 y(l)=\frac{(2l+1)-(2(l\bmod4)-3)}{\sqrt{80}},\qquad
 F=(y^\intercal D y/c-1)^{2j},\qquad m=4j,
$$
where D is the rank-c projector killing the hit vectors and the constant. Work on the independent uniform grid modulo 16 with Fourier coefficients normalized by averaging. Every function of one y has zero coefficient at 4, 8 and 12. The function y has mean zero and second moment one. Let $\phi$ be the conditional characteristic function of the low digits under the retained h masks for fixed setup and frozen other masks. Frozen shifts do not affect its modulus.

The polynomial defining F has total degree m. On a frequency with exactly m nonzero positions, with support S, the only contributing monomial has degree one at every position of S. Thus
$$
   \widehat F(\omega)=c_S\prod_{i\in S}\widehat y(\omega_i).
$$
By Parseval the sum of the squared moduli on this support is exactly $|c_S|^2$. First use the triangle inequality on this support. Apply Cauchy–Schwarz once with one coordinate for each such S and one for each individual nonzero frequency of smaller support. The first squared norm is bounded by the same grid second moment $H_{4j}/c^{4j}$ as before. The second is
$$
 \mathcal S=
 \sum_{0<|\operatorname{supp}\omega|<m}|\phi(\omega)|^2
 +\sum_{|S|=m}\left(
   \sum_{\operatorname{supp}\omega=S}w_\omega|\phi(\omega)|
 \right)^2,\qquad
 w_\omega=\prod_{i\in S}|\widehat y(\omega_i)|.
$$
All sums omit active taps divisible by four. This estimate holds for every D obtained on the current fixed data. In particular it does not require D to be independent of the conditional distribution.

## Summing by parity

For nonzero k outside the multiples of four,
$$
      |\widehat y(k)|=1/(4\sqrt5\,\sin(\pi k/16)).
$$
Indeed the four runs of length four have levels $(-3,-1,1,3)/\sqrt5$ up to cyclic shift. Taking one circular difference gives four jumps with one of them smaller than the others by $8/\sqrt5$. At these k the equal part cancels. The [rational check](short_spectrum.py) uses Machin's formula and alternating lower bounds for sine. The sums x over eight odd taps and z over four allowed even taps satisfy $x\le2.046,\ z\le.827$.

On each support of size m, weighted Cauchy–Schwarz bounds its square in $\mathcal S$ by
$$
                 (x+z)^m\sum_{\operatorname{supp}\omega=S}
                         w_\omega|\phi(\omega)|^2 .
$$
Use [the same moment estimates](../pairgrid/spectrum.md#two-pointwise-bounds) over the setup. Hölder across the h masks uses one marginally uniform native product at a time. For a fixed support and parity pattern, every pointwise upper bound there is unchanged by the choice of lifts. In a lane with odd taps the order is 16 and the binary polynomial records precisely those taps. Otherwise the order is 8 and after dividing by two the binary polynomial records the whole nonzero support in that lane. This fixes all the valuations and hence all the bounds used in the summation, including the minimum-valuation bins. On this parity pattern the weighted sum of each bound, including the factor $(x+z)^m$, is at most
$$
             ((x+z)\max(x/8,z/4))^m\le .736^m
$$
times its unweighted sum. This holds before taking any of the minima among upper bounds on a bin. See [SparseTaps](../pool/modules/SparseTaps.lean).

Let T(n) denote [the upper sum through support size n](../pairgrid/sparse_orders.py) on the complete digit grid. We may include short supports again in the second summand since all costs are nonnegative. The [checked exponents](short_spectrum.log) in the table include density once, using
$$
   \mathbb E_U\mathcal S\le(2^{32}/q)^{2048}
                     (T(m-1)+.736^m T(m)).
$$
Use the resulting upper bound in place of $2S_L$ in [the conditional estimate](../pairgrid/projection.md#a-test-with-restricted-frequencies). The h rows may share a native product. No joint uniformity of their digits is used.
