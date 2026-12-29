# Releasing most entries of each compression upper

Use the unweighted, one-pair prospective law of nswap.md. These optional refinements change only k=32,…,63,240,…,255,320,…,327. Run ntiny.py, plus nhit.py and the boundary exposure checks of nprice.md. The following bounds are on negative log₂ of the tail on a fixed pair or on the maximum as in nswap. This note does not change the weighted global estimates.

    threshold      fixed    all 512   first 80 j
    10000     21.57     15.54     17.68
    11000     28.65     22.68     24.76
    12000     35.67     29.74     31.76
    13000     42.64     36.75     38.71
    15000     58.37     52.97     54.87
    16000     66.29     61.00     62.94
    20000     98.80     93.63     95.48
    24000    131.62    126.50    128.37

For the opening at k=32,…,63 apply the half-row comparison of nprice.md to O₁ row 65, keeping the other three fresh cells. It uses the same omission of the affected terms as ncurve. If the highest axis is zero the comparison instead charges the corresponding event at 2⁻¹²⁶, or for n≥20000 the smaller bound there from the conditional nfixed estimate. The hit on that earlier case is h=1 there. This gives the additional error in ntiny. The row 109 opening remains unrestricted.

## A fresh input to each compression

At k=240,…,255 the extra reading is one upper cell in the width-128 compression. At k=320,…,327 it is in the width-64 compression. Only one branch of each compression is needed, and there is no other binary cell required at the same k. The regular partner is always in the substituted A₁ upper. Use Stock.compression and Stock.compressed in StockFold.lean. We need the unrestricted marginal of the setup prefix when averaging an error test. As in ncurve apply the positive comparison through complete.md first. Discard all later restrictions on the prefix for the error test; the term depending on the upper output is evaluated on a measure dominated by the new grid and the retained variables. Equivalently one can impose the common likelihood weights as in nedge.md. This is a marginal argument, without a claim of uniformity on each setup.

For the branch fed by B₁, the last 512 of the 1024 input field entries before negBits are independent uniform field words from the two independent late formal products of complete.md, by the invertible change to reductions and uppers. None of those input values must be retained. They give four complete fresh length-128 chunks per bit plane.

For the branch fed by D₁ use its entire reduction, freshly substituted while retaining the first 32 big slots, all of S₁, F and the substituted large readings. To justify this substitution use the directions of the D₁ argument in ncurve.md on [132,218). Fix any nonzero dual on the degree-256 reduction, supported on either or both CRT factors. In either case the per-chunk transpose has rank at least 128 by the two CRT factors of degree 128. On one big sign choose 21 free slots in the kernel of the 65 big reduced equations, using zero on the other sign. The low four chunks of each chosen big slot are completely free, because on that single sign projection to the low half is an isomorphism. Accordingly the chunk transpose on the allowed directions has rank at least 21·4·128−511 after imposing D₀. Testing against the same 43 opening grids as in ncurve.md costs four bits per pivot, with fewer than q²⁵⁶ choices of dual. The net is over 30000 bits on these grids. By affine counting this gives the required substitution on good leaves. The reduction supplies two fresh length-128 chunks per bit plane.

## An averaged Fourier bound

Extend the indicated fresh field words after field negation to uniform 32-bit strings. This costs at most η^512 with η=2³²/q. The input bits in the indicated chunks of Stock.negBits are now independent uniform on {0,−1}, independent of the unrestricted prefix and of the other inputs. The number m of independent chunks of width d=128 is 128 or 64 respectively. All remaining chunks of that product contribute a shift fixed with the earlier variables. The shift can depend arbitrarily on the setup prefix.

At a nonzero output character take the expectation over these binary chunks at fixed earlier variables and square its modulus. The shift cancels. Averaging the resulting square over the uniform prefix costs at most 2^(−mr) for a character whose formal-product transpose has rank r on one chunk. Indeed expanding the square gives two independent copies of the binary input. In each independent setup chunk the two transposed values must agree by character orthogonality. Conditioning on the second copy, the rank-r equality determines r bits of the first and costs at least r bits. These m events use disjoint input bits. The unrestricted prefix is legitimate since the squared test after dropping the shift depends only on the prefix, whose original marginal is uniform by suffix.md. All other earlier variables can remain in the compared marginal. By character Parseval and Cauchy, replacement by an independent uniform field output has total variation cost at most half the square root of the sum of these bounds over nonzero characters.

For a width-d upper product keep the first k₀ positions. A character with first nonzero at i has r=d−1−i by the triangular transpose. There are at most q^(r+1−(d−k₀)) characters of that rank. At d=128 take k₀=118. At d=64 take k₀=54. The sum is below 2⁻³⁵⁰ at m≥64 by ntiny.py.

To access the second compression, first apply the same squared test to the full first reduction. A nonzero character on only one CRT sign has rank 64 on each chunk, and all others have rank 128. The sum at m≥64 is at most

    2 q⁶⁴ 2^(−64·64) + q¹²⁸ 2^(−128·64) < 2⁻²⁰⁴⁶.

Replace that reduction by independent uniforms retaining the prefix. Extend its 128 words in the same way for negBits. This supplies all m=64 independent width-64 input chunks for the upper test above. The two comparison errors add; no independence between the two original setup prefixes has been used.

## Charging the remaining coordinates

At most 10 positions at width 128 or 20 at width 64 are omitted since in the latter case the packed cell comprises two digit planes. Allow each an arbitrary logical digit of magnitude at most eight. The Fourier norm of their sum is at most 320 by the packing formula of terminal/fixed.md. The rest of the cell is an independent grid after extending the retained output words. Its transformed mean norm is at most 60 by the operator bound √112 on logical coordinates. For denominator c' in the clean integral, the log price of this cell is thus at most

    grid(22000,60,1) + 320²/(c'−22000)
    ≤ grid(22000,53,1) + 340²/(c'−22000),

since c'≤290000. The two planes use distinct independent digits of the extended words. The extra unknown trace allowance before multiplication by 224 is at most 20·2·64≤3840. Hence one can simply charge this cell by the partial-grid routine of ncurve.md, in addition to the five ordinary fresh cells. The energy test has room for all six. All extensions here together use fewer than 1024 words beyond nopen.py. Their densities and the displayed variation errors fit 1.10 and 2⁻¹⁶⁸, respectively, prior to the optional further error in ntiny.py.
