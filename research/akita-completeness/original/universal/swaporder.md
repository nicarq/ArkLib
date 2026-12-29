# Testing row nine before row eight

Use [triangular.md](triangular.md) with the following order of rank tests, independent of the actual measurement order. On X₃ add rows 6,7,9,8,10,11 after the six response rows. This applies on arbitrary inputs with the stated directional tests. For **every repeated block with at least one nonzero native big position in [1536,2560)**, any query, the intrinsic increments required in this version hold on reaching X₂ except on joint mass below **2⁻¹⁵⁵**. The conditions on the earlier setup kernel are still separate tests. Run [swaporder.py](swaporder.py).

## Changed geometry

The version with seventy late products uses rows 23 through 29, independent modulo their predecessors. One may instead use the forty late products of [fourlate.md](fourlate.md) and its order 11 before 10. Use in either case the reserve of the latter proof as adjusted in the checker. The first B₂ correction, second B₂ test and D₃ opening of row 11 are those of fourlate.md. No changes to their observations are needed.

The earlier directional requirements of triangular.md are unchanged for rows 6,7. Apply the same form to row 9 with a selected donor s in 19,…,22. Hold products 0 through 97 instead of 0 through 161. For row 8 now hold also products 162 through 225 in addition to 0 through 97. In each interior test require the products at the indicated bands to be jointly free. In each exterior test additionally hold all products in that row with a different band from the indicated exterior band. All tests concern the incoming T₂ directions before its values.

| row | donor | interior bands | interior positions | exterior band | first exterior offset |
|---|---|---|---|---|---|
| 9 | 19 | 6–9 | [272,304) | 6 | 272 |
| 9 | 20 | 0–4 | [304,344) | 5 | 344 |
| 9 | 21 | 0–4 | [384,424) | 6 | 432 |
| 9 | 22 | 0–4 | [464,504) | 5 | 504 |
| 8 | 15 | 0–4 | [416,456) | 0 | 416 |

Select just one of the first four lines. The checker verifies that the new reserve of 1420 or 1532 positions keeps every later occurrence to be frozen disjoint from earlier pivots. Row 9 now has just eight preceding interior equations. Even for its shortest interval the surplus on one sign is

    4(32·64−255−128−8·128)−2048 = 516.

For the remaining lines the previous estimates apply. In particular the PAST rows are fixed in each separate pricing marginal. No claim about simultaneous independence between donors is needed. All cumulative later costs remain as in fourlate.md, on paths satisfying the tests.

In the intrinsic T₂ image it therefore suffices for X₂[s] to escape rows 0 through 9, and for X₂[15] to escape rows 0 through 9 together with 16 through 22 on each small sign. The other intrinsic requirements are unchanged.

## Row 15 against more rows

All seventeen of the latter rows are fixed before the L1 point. Use [opening15.md](opening15.md) until the four convolutions are inverted. At most q¹⁷ possible vectors W remain by the same determining-coordinate argument, now in dimension seventeen. The following elementary bound gives at most 8! high-point preimages of every W. It applies even with Boolean axes.

Choose nine distinct eleventh roots ωₖ in a splitting field containing E. With x₁,…,x₈ the high axes set

    Lₖᵢ(xᵢ)=1+(ωₖ^(2^(i−1))−1)xᵢ.

The products over i for fixed k are the evaluations of W at ωₖ. For n variables and n+1 distinct selected frequencies, polynomials of individual degrees at most (1,2,…,n) are spanned by the n-factor products times polynomials of degrees at most (0,1,…,n−1). Indeed expand in the last variable using the n+1 basis polynomials Π_{k≠j} Lₖₙ. These form a basis by evaluation at the distinct linear roots, treating the constant factor for ω=1 by homogenization, or by evaluating first at all finite roots and then comparing the leading coefficient. For a term omitting j, use the induction hypothesis on the first n−1 variables at the n remaining frequencies. Its product has one frequency k≠j and the last-variable expansion already contains Lₖₙ, leaving degree ≤n−1 there. The induction starts with constants in zero variables.

On any W fiber the smaller polynomial evaluation space of degrees (0,1,…,7) thus contains the constants and is closed under multiplication by each coordinate, since every eight-factor product takes a fixed value. It contains every function on the finite fiber by polynomial interpolation. Hence the fiber size is at most its dimension bound 8!. The row-15 price, including the original convolution cost, is at most

    2⁻³⁷⁶ + 2·8! q¹⁷/Q⁸ < 2⁻³⁷⁵.

In fact this argument works for any fixed space of up to 24 dimensions chosen before the high point, with q²⁴ replacing q¹⁷.

## Pricing row 9's donor on repeated blocks

Assume any native position i≥1536 is nonzero. Unless the aggregate root mask is zero its product with the native slot is nonzero in the big ring, by the native unit property and shortness of the aggregate. The zero case costs at most 4096 times the atom estimate of aperture.md. Hence some F[t] for 36≤t≤59 has a nonzero multiplier slot on admission. Select one such t before setup and use the line s=16+floor((t−4)/8), so that an entire product or a half occurs there. For t congruent to 4 modulo eight this choice uses the **last** half on columns [0,64). All such s are among 20,…,22.

At fixed T₀ preserve all eleven setup residue sums on [0,1408) by correcting the prefix freely beyond 255 in this interval. Then restore T₀ at a nonzero position beyond 1407. These operations preserve both formal B₀,D₀ by repetition. F[t] is onto on these directions by a nonzero short slot. Preserve both root compression levels as well at cost at most 636 scalar dimensions. This fixes the entire X₁ except for the upper A₀ quotient, whose digit slots are confined to positions 129 through 140 of row 109. The rank of the target is at least 1412 on a full product or 388 on the half. Use each of the 4096 prospective L1 masks to avoid conditioning on decisions involving the unknown quotient.

On any full interval of 128 columns only X₂ row 6 among the first ten can see the unknown quotient. It visits at most four affected big positions. Allow all 2^(4·6144) possible short contents there. On [0,64) only one position can be affected, costing 2⁶¹⁴⁴. For each candidate the span on a sign permits at most 2^(512·10) packed arrays, each determining the corresponding words of the target. The resulting charge is bounded by

    8192·2^(512·10) (2^(4·6144) q⁻¹⁴¹² + 2⁶¹⁴⁴ q⁻³⁸⁸) < 2⁻¹⁰⁰⁰.

The same donor price holds with s=19 when some t=28,…,35 is active and T₀ can be restored in the stated way. More generally, when some t in 28 through 60 has a nonzero multiplier, require only full rank of F[t] on the kernel of T₀ and the eleven residue sums before compression, and use the appropriate line. For t=60 use s=22 on [960,1024), which avoids the quotient entirely.

Finally combine [initial.md](initial.md), the row-15 estimate above, and [fiveplus.md](fiveplus.md) for the seven late increments. This prices all required intrinsic increments on the claimed repeated-block family. The earlier kernel, reserve and compression hypotheses are not consequences of intrinsic row rank.
