# A complete earlier donor removes the six-row character test

Use tentiles.md. Its six-row regular and face hypotheses can both be dropped under the complete earlier donor comparison of finish3.md. The total price remains the same apart from that comparison's own external exceptions. For example, complete.md under the weak lift supplies a complete earlier donor since X₂ row 24 lies wholly inside the 45 products and the other X₂ entries may be held on the independent digit grid. The repeated setup generally does not supply this comparison. Run tenz.py alongside tentiles.py.

## Observation order

Bound the probabilities used for a fixed nonzero character supported on rows 0 through 5 under the earlier comparison. They concern the actual Z₂ and the pre-L2 history. Drop subsequent indicators, use the 1.01 selection domination on one fresh L2 proposal and a grid density at most two. This is on the good original measure. Keep the later T₂ projections only for the other characters as in tentiles.md. No simultaneous variation through those later comparisons is asserted. Fill the 1024 earlier digit cells on a single row with independent uniform logical digits −8,…,7, keeping other cells fixed. Use the same extension of the three digits for nonpassing proposals as finish3.md.

Fix the prospective masks. By the odd-weight inversion and packing parity argument of finish3.md, for each raw position k the low vector conditional on an attainable parity has independent coordinates with eight choices each. In particular its packed cells, seen by any nonzero K functional on that row, have maximum atom l=8⁻⁴. The reason is prime rank four of the map to K. Distinct k use independent fresh letters. No assertion of independence between low, middle and high digits is used.

## Independent corners over a function field

Use the triple x,y,z at axes 4,5,3 respectively. Leave the first three axes formal and evaluate F on the remaining six Boolean bits. This gives 64 entries in K(ρ₀,ρ₁,ρ₂), indexed by the blocks b of eight consecutive cells. Choose any response row r seen by the character. A low starts at j=8b+i in row r when 3k=512r+8b+i. Each block contains two disjoint private triples starting at i and i+3 for i=(r−8b) mod 3 in {0,1,2}. These use different k across the 64 blocks and affect only their own block. Freeze all other donor positions. The 64 entries are now independent and each has maximum atom d=l². Indeed equality of the polynomials determines their corner values at both private lows. There the contributions from other rows are frozen. This is only a way to count failures of algebraic identities. The actual K character estimate still sums over field-valued endpoints.

Apply tentiles.md to the eight vertices of bits 6,7,8 using four disjoint edges. For common factors depending on z use all eight fresh vertices. A common factor involving any of bits 6,7,8 but independent of z is controlled by three disjoint pairs in that bit over the same function field. The remaining issue is a common factor of A,D,E in axes 0 through 2 only.

## A factor in the low axes

If such a factor exists, every difference of corner values of F changing x or y or both, leaving z and all other bits fixed, has that factor. This follows from F=Axy+Dx+Ey+gz+h in tenmerge.md. Its variable set S⊆{0,1,2} is nonempty. Each difference is a product of that factor and a polynomial independent of S by individual degrees. At the upper low corner j=7, either all differences vanish, or their values must be proportional with a common scalar to the respective values at some j′<7 that differs only in S. Indeed choose any other assignment on S at which the factor is nonzero. If the only nonzero assignment is the all-ones assignment then all differences vanish at j=0. These are nine alternatives in total.

For j=7 or 0 take the 21 indices b<63 with 512r+8b+j divisible by three. Switch x,y to get b′ among b xor 2, b xor 4, b xor 6 with b′−b≡2 modulo three. Consider the 21 differences using these switches. Freeze all donor positions except the 21 lows just identified. The only varying entries among these differences and their references at j′<7 are the targeted low entries at 8b+j. Indeed a target only affects its own row at that entry and the following two. The omitted final block ensures the triple does not cross a row boundary. The switched blocks have residue two higher than the target class, so none is a target block or a block immediately following a target. The reference in a target block occurs before that target. The checker enumerates these positions. Independence and the atom l cost at most 21 l²⁰ for membership in any fixed line, also if the reference vector is zero. This is a separate marginal from the preceding two-triple calculation.

## Domain and prices

On the passing polynomial tests use the ordinary field estimate of tentiles.md first restricting axes 6,7,8 away from Boolean values. To restrict axes 3,4,5 also, subtract the six single faces by the first Bonferroni identity for their indicators, with error in absolute value at most the sum of the fifteen pair probabilities. A nonconstant face polynomial has bias ≤8/(Q−2) on the first restricted domain by summing an active axis. A constant face has probability at most d³¹ on the donor grid by equality of the 32 corresponding independent entries in the function field. This argument works also for each of the twelve unrestricted single faces in the fallback. Thus the regular good bound increases by at most

    (Q/(Q−2))³ (6·8/(Q(Q−2))+15/Q²)

beyond the existing M term, since that term already pays the density for all six axes.

On the original good submeasure the total bad-algebra mass per such character is at most

    2.02 [(12d³+9d⁴)⁴+3(4d³+d⁴)⁴+(d²+d³)⁸+3(d⁵+d⁶)³
          +3d¹⁶+9·21l²⁰+6d³¹].

Constant F costs at most 2.02 d⁶³. The good single-face estimate before averaging the earlier data is 7/Q with only 2.02 d³¹ additional integrated error. Use the maxima of the respective errors for the two kinds of characters when normalizing the four complete Fourier lists of tentiles.md. The same Markov steps now apply to the entire lists. The regular good price with its correction and the two weighted bad allowances is still below 2⁻¹⁸⁸, the fallback error below 2⁻¹¹⁰, and the common discard below 2⁻¹⁵⁵. The ten-row estimate therefore follows without any six-row incidence assertion left to assume.
