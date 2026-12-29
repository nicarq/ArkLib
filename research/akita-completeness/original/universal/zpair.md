# Interior Z through a common sum constraint

This alternative to [z24.md](z24.md) allows each target to have a prescribed coordinatewise sum. In particular no direction changing the sum of the eleven phase products on any word is required. It replaces the six interior response tests with six earlier linear tests before T₁, with joint price below **2⁻¹⁶⁷** on meeting them. The tests themselves are not priced in general. Run [zpair.py](zpair.py).

Use the pricing marginal of z24.md, including the prior integration of [twinB.md](twinB.md), and its sign and list argument. Test the rows in order 0,1,4,3,5,2. Take 32 offsets j at step three, starting at 288 for rows 0,3, at 304 for 1,4 and at 272 for 2,5. Use k(s,j)=floor((512s+j)/3) for the current and preceding rows. The current k(r,j) are two aligned consecutive blocks of sixteen, thus two entire 256-word chunks per participating T₁ index, with possibly different indices for the two chunks.

On each of the five X₂ rows 24 through 28 take the 512 words giving those 32 cells. These ten 256-word chunks are disjoint even identifying all phase copies. None contributes to any tested preceding row, nor to a different X₂ row on the current tested columns. The checker verifies this. Hold the raw T₁ chunks of every other contribution at the required k, as well as all raw products needed for the second D₂ at these j. The latter use only X₂ openings in rows 0 through 19. Keep A₁ and D₁ as in z24.md. Require the projection on the five 512-word lists to contain the kernel of their coordinatewise sum. This is a scalar linear image inclusion with all multipliers known prior to the readings. Equivalently require any of rows 25,…,28 to move freely with opposite change to 24, all other selected rows fixed.

## One pair of masks

On each prospective L2 tuple use the mask of X₂ row 24 and the first among 25,…,28 whose difference from it has order v≤74 at X+1 modulo two. Such a choice fails with probability at most

    (2^(128−75)/2⁹⁸)⁴ = 2⁻¹⁸⁰.

Indeed each other mask support is independently uniform on 2⁹⁸ distinct choices by [StockSampler.laterMask](../StockSampler.lean), and a fixed residue modulo (X+1)⁷⁵ allows at most 2⁵³ vectors. This choice does not use setup. On the remaining tuples retain the other three lists and the sum of the chosen two. The first list y is uniform on 512 field words. Denote the other by y′.

In (ℤ/16)[X]/(X¹²⁸+1), multiplication by this difference has kernel size 2ᵛ. To check this, put α=X+1. The binomial identity gives α¹²⁸ equal to two times a unit, since the remaining factor has odd constant term as a polynomial in α and α is nilpotent. A polynomial of order v<128 modulo two is thus αᵛ times a unit. Its multiplication cokernel has size 2ᵛ by reduction modulo αᵛ, and the finite kernel has the same size. The packing map modulo sixteen has kernel 2⁴⁸ by z24.md. Hence composing packing with multiplication by the difference has kernel at most 2^(48+v).

For each field word the two representatives of y,y′ have a prescribed sum modulo q. Their actual integer sum has at most two possibilities since both lie in the common representative interval of length q. Enumerate these choices at total cost 2⁵¹². For each choice, enlarge the first words to all 8-plane balanced radix-16 digit strings, at density at most (2³²/q)⁵¹². Count in increasing digit order. Once the earlier planes are known, the digits of y′ at the current plane modulo 16 are the negatives of those of y plus a known vector, by integer subtraction with carries. The current low **response** thus acts on the fresh digits of y by precisely the packed difference map just bounded. A prescribed low response cell has maximum probability 2^(−464+v). This argument is triangular over all eight planes, so no conditional independence of y′ is needed. Off the actual representative intervals, extend by the same modular subtraction. Every true path occurs within the stated count.

## Rank cost

As in z24.md enumerate all early B₁ bits and second Y-branch bits required by the preceding and current rows. Their costs for the six tests are respectively 0,0,4096,3328,2688,4736 bits. The other suffix entries used are fixed or supplied by the independent late reductions. The C₀ and D₂ maps, and every earlier response on the selected positions, are then fixed. The worst surplus including all target sign functionals is

    32(464−74) − 512 − 4736 − 2048 − 512·7 − 11·127 = 203.

Sum over both signs and six rows, and over the 4096 prospective tuples including the mask exception. This proves the claimed interior implication with the same other requirements as z24.md. A full projection of all Y words retaining these other readings immediately suffices when present. The sum version is also consistent with an entirely fixed constant Fourier mode.
