# Repeating signs on a common mask support

Use [longrows.md](longrows.md) on r=1,2,4,5,10,11, now for three selected bands. Let a=⌊D′/8⌋ and K=cost(a) as in [rich.md](rich.md). Write b=⌊4a/5⌋. The one-free-row bound on any fixed set of s variable masks works with

    k=K+163−b,    v=125611+5b.

Thus total positive excess over k can be bounded by v or a sufficient test applies. The checker [parity.py](parity.py) leaves D≤34700 under failure. This is an intermediate bound, not by itself the three-band comparison.

## Two counts on the same list

Consider bad arrays on one band. For each of the three types of active small signs let d be the parameter dimension for the supported pullback vector. Thus d≤a for both and d≤a/2 for one. Let e be 128 or 64 respectively and m=16 or 256 the grid size. As in rich.md the output is a fixed linear map from the rank-one cone on dimensions d,e. Let p be the projection rank of the pullback space onto the low-plane cells of L, using precisely the active small signs. The projection keeps whole cells. For any allowed dual inverse its rank is the same p, since all the changes of variables act separately by invertible maps in those cells. Use weight w=4 for both signs and w=8 for one, with u=a or ⌊a/2⌋ respectively.

* If wp≤wu−b, list only the low planes. The parameter space for the first factor can be replaced by its p-dimensional image there. Thus the count of rich.md saves at least b bits relative to its term with d replaced by a or ⌊a/2⌋. This includes p=0 when all low outputs are zero.
* Otherwise list whole arrays, but fix the parity of each low digit on L. The grid on the low cells now has size 8 or 64 per scalar. This saves at least wp/4>b−1 bits.

For the latter claim use the successive grid slices in rich.md, always testing low outputs first. If they become constant after j<p dimension drops on a component, the remaining dimension is at most d+e−1−p. Indeed on the open set of invertible inverses, normalizing one inverse coordinate to one leaves at most e−1 parameters for it and at most d−p more for the pullback vector at fixed low outputs. This follows also by solving on the finitely many charts of nonsingular p-minors. Discard components disjoint from this open set and the zero tensor. Thus stopping low slices early cannot worsen the bound of p reduced factors, and the original degree bound still holds.

Indeed wu≥4a−4, so in the second case wp/4>(4a−4−b)/4≥b−1. The saving is integral. The sum over types therefore costs at most K−b bits on either list, with the parity specified on the second. Use the full cost K when the parity has not yet been specified.

## Recovery

Every column of L includes the low and middle planes. Work over the ring B modulo 256 of [bothends.md](bothends.md) with π=1+Y. Take p₀≥2⁻¹⁴⁹ on the s chosen masks at fixed setup and outside masks. One of the two list cases contains at least 2⁻¹⁵⁰ mass. For the first case use s ordinary witnesses in that case. Their low digits give the one-free-row test of [lowmask.md](lowmask.md).

For the second case take the first passing bad witness in that case with supports for which the conditional mass over signs in the same case is at least 2⁻¹⁵¹. This succeeds with probability at least 2⁻¹⁵¹ by averaging. Holding the supports fixed, repeat just the signs for max(0,s−5) more witnesses. Their low parities agree with the first array by the mask formula. After subtracting the first response and dividing by two, their difference masks modulo 2 have atom at most 2⁻³¹ at each mask, since the independent signs on the given support are recovered. Apply the low quantile construction of lowmask.md to these divided differences. There are always at least six unpivoted masks before each new pivot. Thus bad binary divisibility costs at most 2⁻¹⁸⁶ before restrictions, and every chosen pivot has order below 128. The divided equations are valid modulo 128.

Normalize each triangular pivot row by its diagonal power of π and unit, retaining equations modulo π⁷⁶⁸. Eliminate these variables in the remaining ordinary witness differences with the resulting unit triangular matrix. This updates each unpivoted coordinate by adding a fixed linear combination of the earlier pivot coordinates. Take the remaining min(4,s−1) ordinary witnesses in the same case with fresh supports and signs, for a total of s. Apply a new low quantile selection to their updated rows. At least two unpivoted positions remain at each step, so binary divisibility costs at most 2⁻¹⁹⁶ by fixing earlier pivot coordinates. Normalization now leaves precision at least π⁶⁴⁰, more than the π³⁸⁴ required to recover the raw slots. The final free mask position is common to all L. The rank argument applies to differences of any two solutions, so no choice of division in the observations needs to be listed.

In all blocks use a 1/128 quantile, discarding less than half the mass over at most 44 steps. Each step costs at most 159 bits out of the 163 allowed. Fixing these repetitions first in the reverse count is valid because sampling a fixed support with fresh signs uses randomness independent of the setup. At most five arrays require the full cost K. Together with the free-row count, the grid bit and the 170-bit price this gives the stated budget. Allow both list alternatives when charging the setup price.
