# Full donors with any two lost native signs

Keep the attainable-image far-tail lift of disjoint.md. Instead of its other tests suppose **only** that the sum of the two sign rank deficiencies of M from 1024 is ≤2. No location, projection of fixed rows, nor hypothesis about coefficients in a relation is needed. Then the complete.md conclusion holds with joint exceptional price **<2⁻¹⁸⁷**, using the original 4096 L1 proposals. This is for fixed input, point and returned root proposal satisfying the lift. The last probability calculation uses the L1 support law, not conditioning on an individual L1 mask. Run hole.py.

On each big sign choose a basis subset of native rows. Delete the union E of the two omitted lists, so |E|≤2. The remaining whole products are jointly independent uniforms. The deleted products can be arbitrary functions of these and of further independent setup randomness. Nothing below freezes their values at a cost of zero.

## Root and non-anchor products

In [640,1408) remove each big position hitting a deleted digit in any of the eight B₀ slices. A native row is exactly eleven big slots in its own slice. Thus at least 746 positions remain. The B₀ proof in suffix.md applies there with 8·746r−511 scalar rank and price <512·2⁻¹⁰⁶⁰⁰. The free prefix and root observations are as in disjoint.md.

Use complete.md through its non-anchor products with the same directions. There are at least 26 big free sign positions before the 2044 scalar conditions. Apply the one-sign argument of disjoint.md separately on each sign as in packet.md. For this rank probability alone enlarge the entire native vector to independent field products at density at most q^(2·1024), by the scalar rank deficiency. All earlier readings that matter in the tested equations use the same prior prefix marginal as in complete.md. In particular the actual root high term is avoided throughout. The remaining price on a sign is at least

    floor((16(26·1024−2044)−2·26·256)/3)−32768−65536 ≥ 28000 bits

before the digit density two. The two separately sufficient projections add. No such enlargement is used for the anchor or the final comparison.

## Anchor and removed positions

Start with the 208 positions of window(66). Remove the local column of every deleted big slot of S₁, and both D₁ big positions for every row of S₁ containing any deleted slot. At most 11+4 positions per deleted product are removed, since a run of 11 slots can hit at most two rows. At least 178 positions remain. Every relevant raw eleven-plane group of row 66 there is internal and belongs to a nondeleted product. Vary the field words in these groups while fixing all remaining **nondeleted** products and words. The deleted products, even if they change with every varied word, affect none of the constrained multipliers on these positions: their raw slots and all affected D₁ openings have been excluded. They can also affect the root high quotient only in the range already avoided. The substituted B₀ and initial prefix readings have their usual independent law in the rank estimate. This uses no independence for D₁ values.

For each prospective L1 mask use the actual anchor transposition of suffix.md and the shortening estimate of complete.md. With r the Hankel rank the scalar equation rank on the raw digit variables is at least

    R(r) = 69r−floor(2044r/256)    for r<128,
    R(r) = 69r−2044                otherwise.

At any one coefficient index there are at most 19 top planes over the original window. Thus for r≥2 there are at most 19r top pivots in the complete.md bound. Summing the costs with the projective counts gives the term high in hole.py.

## Rank one

A projective rank-one Hankel matrix is evaluation at a point a of the projective line over F_q. For a fixed such point the dual pair of suffix.md is unique up to scale. Write m for the expanded mask, supported on 31 of the 128 positions divisible by 16. Write

    vⱼ = evaluation at a of red(Xʲ m),      0≤j<2048,

using homogeneous degree 2047 at infinity. This is the functional on the raw multiplier in each slot after applying the mask. Group the independent input field words by their index modulo 256. If vⱼ is nonzero then the group j mod 256 alone supplies the full equation rank R(1)≥62. Indeed each projected slot has that coefficient available separately, and one nonzero coordinate of the rank-one input functional suffices. The slots use distinct raw digit coordinates, though some may belong to the same field word. All the other digits of the same group are allowed to vary too.

As in the six-group argument of group29.md and the general Fourier argument of outer.md, for any even n distinct such groups the chance of the equations is ≤cₙ⁶² on the full grid, where cₙ is the central atom of n independent uniform four-letter variables. This bound uses the whole input group, including the translated top lifts. In an even power, first project away the span of the top-digit columns, test the lower pivots and then test the top pivots conditional on the lower letters. There is no conditioning loss from the unvaried letters inside the same group.

For finite nonzero a the recurrence is

    vⱼ₊₁ = a vⱼ − (1+a²⁰⁴⁸) m[2047−j],     v₂₀₄₈ = −v₀.

The factor 1+a²⁰⁴⁸ is nonzero by the big CRT degrees. Each block of sixteen consecutive entries beginning at a multiple of sixteen is geometric and is either all zero or all nonzero. There are 31 nonzero impulses on the cyclic block boundaries. Each touches at least one nonzero block, so at least sixteen blocks are nonzero. At most eight share a start modulo 256. This gives at least 32 different residues and costs (q−1)c₃₂⁶² for the union.

At zero and infinity the functional reads respectively the constant or last coefficient after a signed rotation. Its number of occupied residues modulo 256 equals the number s of occupied residue classes modulo 16 in the unexpanded mask support. This lies in [4,16]. At each value use n=2 floor(s/2). By the actual 129-bit L1 law there are 2⁹⁸ possible colex ranks, each used once, so the mass of that value is at most

    min(1, binom(16,s) binom(8s,31)/2⁹⁸).

This counting upper bound does not require a full uniform support law. Average the endpoint prices over these masses. Include the digit-grid factor two once and union over the 4096 proposals. With the previous prices and the untouched late B₁ estimate of complete.md this gives the claimed bound.
