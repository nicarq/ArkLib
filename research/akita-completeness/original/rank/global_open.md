# All twelve opening products with the formal D₁ reading

Use [variant.md](variant.md), its fixed zero query, the ordinary and big cells of [geom.md](geom.md), and the original shared setup. This is a pre-T₁ projection estimate. A band has 64 big setup cells, each containing sixteen ordinary cells. On each of bands 0 through 3 reserve the six odd big slots 2t+1 with

    t ∈ {20,21,22,26,a,b},    a ∈ {24,27},    b ∈ {28,29,30,31}.

The choices may differ between bands. For D₁ use either of the following additional conditions, with overlap allowed.

* At least seven of the odd big slots 195,197,…,217 are available.
* At least eleven of the odd big slots 133,135,…,191 are available, including the six specified slots of band 2.

Then on the indicated slots the formal D₁ map and the twelve T₂ products of source rows 12,13,14 on the four bands are jointly onto, except at total mass **below 2⁻¹⁵⁷**, simultaneously over all such choices. This concerns linear maps on the specified slots before killing other T₁ readings. It is suitable for use in the odd-slot step of geom.md. In a version of that proof using all these outputs the dimension d there becomes 511+12·128=2047, so the lost-rank allowance in its small-Hankel correction is 16r.

Use the signed cosine and extension conventions of StockSource, in particular the degree-four field K of size Q=q⁴, q=2³²−99. As in [opening.md](opening.md), Pᵤ denotes the length-256 list of components 2 and 3 of the field opening of S₁ row u. Each odd slot has eight width-256 radix-16 planes of this list. For the packed T₂ product apply Stock.pack separately to the two halves of each plane.

## Source rows 12 and 13

On any occupied odd slot a nonzero packed ordinary cell is nonzero on both CRT signs, by the short-coordinate argument in [combine.md](../terminal/combine.md). More generally the projection of a whole packed cell to one sign determines the raw short digit array uniquely. Hence a prescribed list of sign projections determines Pᵤ uniquely. Each reduced product is over F_q[X]/(X¹²⁸+1). To prove rank two for these rows it suffices to exhibit nonzero row 12 and nonproportionality on each sign.

First consider points with no Boolean reading axis. For row 12, use weights at columns 64,66,68,2a+24,2b+24 on the indicated singleton rows. The weight at 66 uses h=15 and all others h=0. The extra scaled term in row 20 uses odd coefficient indices, so cannot cancel this even-index test. Divide by the first weight. The four successive ratios each introduce a new highest differing column bit. Given the h axes, replacing each non-Boolean coordinate by its ratio to its complement gives an independent uniform variable on the Q−2 values excluding 0 and −1. Each successive weight ratio is a nonzero multiple of such a variable or its inverse conditional on the earlier axes. The probability that the five weights lie in a subspace of dimension at most two is bounded by

    L = (q²+q+1) ((q²−1)/(Q−2))⁴.

Indeed after division a two-dimensional subspace containing 1 suffices, and there are q²+q+1 of them. Thus some weight has nonzero projection to components 2 and 3 outside this exception.

For row 13 use S₁ rows 52,53,54,32+a. In each take the smallest column c congruent to 2u modulo 6 (for u the S₁ row), and also c+12,c+24,c+48,c+96, replacing c+12 by c+6 if c=4. These are active unit columns, excluding 8 in row 52. The shift at column 0 of row 54 only changes the h value to 15. The same highest-differing-bit argument applies. Therefore outside four more L exceptions each of these four rows has a unit-column mask of nonzero projected weight.

Fix a slot where row 12 is nonzero. For either sign one nonzero ordinary coordinate there determines the putative proportionality constant after observing row 13 there. Among the four indicated row-13 slots there are at least three others. In each of three such slots fix all root masks except the specified unit-column mask. These masks are independent of one another and block zero, and the root first attempt always passes. Their contributions to the respective Pᵤ are injective since the mask entries occur separately at even i, multiplied by the prescribed nonzero component pair. Thus failure to add rank on at least one sign fixes one of at most two possible signed root masks, each of atom 2⁻¹²⁸ by the two disjoint support ranks and 41 signs. The probability that all three fail to add on both signs is at most (2·2⁻¹²⁸)³<2⁻²⁵⁶. Thus the first slot and one other suffice jointly on both signs.

## Single Boolean axes

Discard points with two or more Boolean axes, at cost ≤4 binom(12,2)/Q². With one Boolean axis, every specified surviving weight has probability at most (q²−1)/(Q−2) of zero projection to the two retained components, by varying one of the other axes. On any surviving ordinary column bit other than the lowest, at least one indicated row-12 weight survives, allowing also the extra scaled term at column 11. Each of the four indicated row-13 slots has a surviving ordinary column. For the lowest bit selecting even columns use the same argument. For an h axis selecting zero, row 21 loses its shifted entry but the other indicated row-12 weights include ordinary ones, and row 54 has ordinary alternatives. Thus use the preceding proof with one surviving weight for row 12 and one for each of four row-13 slots.

For an h axis selecting one only the shifts at S₁ rows 21 and 54 remain. They give distinct slots t=21,22 and are nonzero except on the indicated weight exceptions. In all these single-Boolean cases except the next one a union bound of 10(q²−1)/(Q−2)+2⁻¹²⁸ per pattern suffices.

When the lowest column bit selects odd columns, both rows have only slot t=20. The two masks occur on the odd indices of the corresponding P lists, at columns 11 and 9. Their weights have joint law dominated by two uniform K variables at cost (Q/(Q−2))². Indeed hold all other coordinates except column bit 1 and one h coordinate. The two weights are then a common nonzero multiple of z(x,1−x) with z and x independent uniform outside {0,1}. This map is injective.

Recombine the eight plane projections on each half of the slot with powers of 16. On either sign the result is the pair of retained weight components times the same nonzero projection of the packed, odd-indexed root mask. Nonzero follows by short injectivity. Thus any proportionality on either sign implies that the two two-component weight vectors are dependent over F_q, including the case of a zero vector. This costs at most (Q/(Q−2))²(1/q+1/q²), multiplied by 1/Q for the selected Boolean coordinate. The condition is common to all slot choices and both signs.

## Adding row 14 and D₁

Use the T₀, B₀ and actual aQuotient₀ comparison of donor.md. For this marginal alone use [raw.md](../terminal/raw.md) with j=0. That proof uses only the root comparison, before any T₁ rank statement, so it does not depend on this opening test. The exception for S₁ row 65 is irrelevant. All Pᵤ for 66≤u≤108 can now be taken independent uniform over F_q^256, with the 1.01 and 2⁻¹⁷⁸ charges of raw.md and the earlier grid costs. No setup direction in this proof is chosen by conditioning the original law on a successful rank test.

At each choice of six slots the same three source rows occur, regardless of band. Choose two pivot coordinates for rows 12,13 on each sign, reveal row 14 on the corresponding slots and use a third slot for its nonproportionality test against the span. This prescribes an entire further Pᵤ under dependence. Thus the cost over two signs and eight choices is ≤16/q²⁵⁶.

In the first D₁ alternative, the indicated seven slots correspond to t in 97,…,108. Any given seven uniform homogeneous forms Pₜ of degree 255 have a common projective root with probability at most q⁻²⁵⁶+255/q⁶. Use the first as a seed and bound each further evaluation by one independent scalar equation. Without a common root the full 511 formal coefficients are free by the homogeneous multiplication argument of family.md. These corrections only change the opening products on band 3. Clear those last using its six slots, which are beyond the D₁ support. Changes from the other opening bands can thus always be corrected.

In the second alternative likewise clear band 3 last. It suffices to achieve joint rank of D₁ and the three opening products on the eleven indicated slots of band 2, after the opening changes of bands 0 and 1. A relation with zero D₁ part is excluded by the proved rank of the three products. Normalize the nonzero part α on D₁ projectively and denote its 256-square Hankel rank by r. For fixed α and fixed functional μ on row 14, the functionals on rows 12,13 are determined by at most two slots per sign. The same at most two slots suffice on both signs by the common-pivot argument above. In the h-only case they are the two distinct slots already identified, and in the odd-column-only case use just the one common slot.

Freeze Pₜ on those at most two slots. Every remaining slot now prescribes a value of

    (H(α)+G(μ)) Pₜ,

by recombining all eight plane equations with powers of 16. Here G is exactly the direct sum of two packed negacyclic maps in the mixed-row calculation of opening.md. If μ uses h CRT factors then the rank is at least max(|128h−r|,64h−12), by that displacement calculation. The price for nine independent slots is q to minus nine times this rank. There are at most 8 q^(2r−1+64h) choices by the projective Hankel count in tile.md and the two signs. The difference of exponents is at least eight in every case. Even a union over all eight choices of the original six slots and all binom(30,11) choices of the eleven locations is included in next_rank.py.

Run `python3 -B next_rank.py`. The program checks the marker lists, bit patterns and costs. The initial root comparison is charged conservatively at factor two on the combined price and its negligible preliminary failure belongs to the root estimate.
