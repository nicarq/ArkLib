# Partial T₁ extraction even when the root pins the entire setup prefix

This is a written lemma for the stock honest coefficient process in original/Challenge.lean. It has no tail or prefix-lifting assumption on the native input and no assumption on its ordinary query. The input hypothesis is only the dimension of its native image, prior to drawing any coins. The conclusion is local to a prescribed pair of L₂ columns. It is useful when conditional rank on the entire S₁ transcript is unavailable. Run python3 -B extraction.py for the integer margins and geometry.

## Statement

Write q=2³²−99, D=2048, R=F_q[X]/(X^D+1). Use the original setup tape of 2560 elements of R. Regard the 1024 by 2560 array in Stock.native as a matrix M over R. Its two CRT factors are fields of degree 1024 by the order of q modulo 4096 (as in original/rank/donor.md). Let δ be the sum of the two deficiencies from row rank 1024. The scalar deficiency of T₀=MU is 1024δ.

Fix any admitted root, query and selected passing root mask. This conditioning is harmless because root search uses no setup. Fix the L₁ point and a single prospective valid L₁ mask tuple independently of setup. The statement is uniform in all these choices. Compute S₁ and T₁ as in Stock.next and Stock.images, including the whole actual root suffix. Fix j in [0,512). Read the 60 cells at indices j+512i, 0≤i<60, of S₂. Here a cell is 128 consecutive entries. The fixed j is chosen before the setup. Use the following data.

* For the 24 cells in [0,12288), retain the actual Z₁ digits. Off passage extend a digit by the corresponding integer balanced digit of the unwrapped prospective response, with no field adjustment. On passage this is exact by the range in Stock.admits.
* For [12288,15808) take the actual E₁ opening readings. For [15808,29888) take the T₁ readings. In either case the underlying read for a cell is a contiguous segment of 128 field words before digit decomposition. Retain every such T₁ segment of index t<65. Let Y consist of all the other T₁ segments specified in the table.
* Retain the root suffix, the full formal B₀ and D₀ readings, the actual first quotient aQuotient₀, and the compression readings used below. Retain the indicated E₁ readings. The root mask and point and the fixed S₁ rows 0 through 64 are allowed as well.

| δ | Y indices among touched segments | Retained E₁ |
|---|---|---|
| 0 or 1 | 65…109 | Every row except 65,109 |
| 0,1 or 2 | 66…108 | Every row, hence also the full consistency quotient in S₂ |
| 0…3 | 66…108 | All segments entering this pair |

In the first line one may also retain the actual E₁ segments entering this pair at 65 or 109. They occur only when neither 65 nor 109 is a touched T₁ segment. In the last two lines any touched T₁ segment at 65,109 is omitted from the data entirely. Apart from consistency as indicated, the later S₂ suffix at [29888,30536) is not retained. Neither is the rest of S₁, the entire z₁, the L₁ pass indicator, or the remaining setup direction space.

Let W be all retained data other than Y. The joint law of (W,Y) differs in total variation by less than 2^−179 from its own W marginal times independent uniform field words for Y. These words may then be extended to independent radix-16 digits at cost (2³²/q)^|Y| on nonnegative tests, where |Y| counts scalar words. Packing remains deterministic. This statement compares a marginal **before** the L₁ nonce selection. For a [0,1] majorant on actual selected paths depending only on the designated variables, first bound the selection by the prospective law times 1.000000002 using the uniform L₁ rejection bound of carry/argument.md. Drop passage only after using its pointwise consequences. The law of a selected tuple need not itself have the displayed total variation property. No price from a later successful decision may be included as part of W.

## Isolating the root outer product

All setup addresses here are original. After observing T₀, work on the directions K preserving both T₀ and the first 256 big entries of U, then impose D₀ and the upper product with z₀, the latter equivalent to preserving aQuotient₀. Use the linear parts only. The last two readings together cost at most 511+2047=2558 scalar directions. All these maps are known without the values of the T₀ digits. Read the eight formal B₀ products of length 511 at degree 256. For a tuple λ of eight duals denote by Hλ the 256 by (8·256) horizontal concatenation of the associated Hankel matrices and let r be its rank. The multiplier of B₀ in each slot of the setup is formed from the corresponding raw digit cells of T₀ in the eight slices. Thus the question whether λ kills all B₀ changes on K is a system of linear equations on those raw digits. Its equation rank is the dimension of the image of K under the map applying Hλ transposed separately to each setup slot. This is the transpose rule of original/rank/tile.md.

Choose at most δ omitted T₀ output rows so that the remaining rows are jointly uniform. Indeed take the union of the rows outside a row basis on either sign. Remove from use the 88 degree-256 slots of each omitted row at its local position in the outer product. For testing, require directions to vanish in these slots, a condition common to every λ. This makes the equations independent of the omitted digits. Call the resulting rank of the transposed map s(λ). For several tuples use the stacked map, with t the dimension of the sum of all their Hankel column spaces. Its rank is at least

    ct−2558,    c=1024−84δ.

To verify this, first work with directions supported in big slots [256,1408) preserving T₀ alone. On each CRT sign their dimension over the corresponding field is at least 1152−(1024−δ_sign)=128+δ_sign. Pick that many freely projected big coordinates on that sign. Each has four independent 256-word slots in its first half. Its second half is the same four slots times a common nonzero scalar, since multiplication by X^1024 is scalar on that sign. Therefore each such coordinate contributes 4t independent scalar outputs of the stacked map. The two signs have disjoint output subspaces, by the opposite relations between the halves. This gives (1024+4δ)t. Suppressing the omitted slots can lose at most 88δt here because each omitted T₀ output occupies exactly eleven big addresses. More precisely, **discard** the big addresses in the choice of free coordinates by first restricting the two sign kernels to directions zero there. Each omitted image can cost eleven dimensions on each sign, or 88t total. Then impose the remaining 2558 equations. The argument needs no invertible submatrix of M in the tail.

Call a tuple poor if s(λ)<144r+80, ignoring the zero tuple. Except with probability <2^−181 every annihilating tuple is poor. In fact the exact Hankel count in tile.md is at most 2q^(9r) for r<256 and q^(8·511) at full rank. Divide by q−1 for projective choices. For each fixed tuple extend the independent retained T₀ outputs to a centered 32-bit grid at density <2. The ten low balanced digits are independent uniform in [−4,3] and the top has four possibilities of mass 1/4 conditional on them. Use scalar pivots as in donor.md. A word with k>0 low pivots and no top pivot costs at most (5/4)8^−k. With a top pivot it costs at most 8^−k/4. These bounds follow by fixing all nonpivot lows, enumerating any nonpivot top of a word with a pivot, and solving for all pivots simultaneously. Thus the equation event has probability at most 2·2^(−2s(λ)). Summing for nonpoor tuples gives the stated price. The full-rank term uses s≥256c−2558.

All poor tuples lie in a deterministic dual space E of dimension at most 8T whose every element has Hankel rank at most T. The values of T at δ=0,1,2,3 are 3,3,4,5. To see this, start with a poor tuple of largest rank n, then adjoin poor tuples strictly increasing the aggregate column-space dimension until they span all such spaces. The largest possible n obeys cn−2558<144n+80. At final dimension t at most t−n+1 tuples were used, giving

    ct−2558 ≤ (144n+79)(t−n+1).

The table follows by testing n. Take E the span of the poor tuples. The common left kernel contains the degree-255 multiples of a single homogeneous form of degree t by the least-common-multiple argument of tile.md, since t<256. Each component functional vanishes on the degree-510 multiples of that form, leaving at most t free parameters. Thus dim E≤8t and every linear combination still has rank ≤t.

Choose coordinates of B₀ with the first h=dim E dual coordinates a basis of E, completed to a basis. On a good T₀ leaf fix also the setup prefix of 256 big entries, D₀, and aQuotient₀. Given the first h B₀ coordinates, the other coordinates are independent uniform. Indeed an obstruction on the remaining kernel would extend to an annihilator of the whole B₀ map outside E. Replace the latter coordinates by new independent uniforms and retain the actual first h coordinates computed from U. The resulting auxiliary law agrees on the good histories for every data item in the claim, since all subsequent setup uses in these data lie in the preserved prefix. In particular the T₁ products use only that prefix. The bad event is determined by T₀. The unconditional variation cost of the substitution is at most 2^−181. We now use the full auxiliary law without conditioning on the good event. This exception is common to the choices of j.

## Affine sections in the auxiliary law

Fix the newly independent complementary coordinates. For each possible β in F_q^h, provisionally set the remaining B₀ coordinates to β and retain the **indicator** that the original h readings equal β. Charge a sum over β at the end. The actual B₀ is now available to compute the suffix. On this branch expose only the following linear or adaptive-linear readings before applying the Fourier estimate.

| Reading | Maximum scalar cost |
|---|---:|
| D₀ and aQuotient₀ | 511+2047 |
| Two first formal compressions | 2·255 |
| Upper parts of two second compressions | 2·63 |
| f fixed T₁ segments of indices t<65 | 128f |

Here f counts just segments queried at this pair. These are linear in U because z₀ and e₀ are fixed. The first compression maps have fixed bit multipliers once B₀,D₀ are fixed, the second once the first readings are fixed. No final reductions of the second compressions are used. The sum of costs is d. On each leaf before restoring the indicator U is uniform on an affine section of codimension at most d. The auxiliary assumption β is not used to condition this section. In particular no nonlinearly conditioned input is being called a uniform field word. The entire root suffix is determined. Rows 65…109 of S₁ now consist of the actual raw T₀ digits and fixed offsets.

Parameterize the setup by all 1024D words of T₀ together with independent complementary coordinates for the kernel of M. Before the adaptive readings this gives a uniform linear subspace of codimension 1024δ in the larger coordinate space. On our leaf it is an affine subspace of codimension at most d+1024δ. The map back to U is linear on the ambient space by extending a section of M from its image, and injective on the allowed space.

## Quadratic cross term

Take a nonconstant character of Y. If it has a nonzero component in an interior row t∈[66,108], use the first such row. Otherwise choose the first endpoint t=65 or 109 where it is nonzero. Let A comprise k scalar T₀ words whose eleven digit planes are entirely inside row t. Take 185 complete groups of 256 words in the interior and 93 groups at either endpoint, hence k=47360 or 23808. Indeed the raw block starts at big address 16768, ends at 28032, and the endpoint rows have exactly 128 big entries of raw data each. Inside the raw interval the 256-word planes group in elevens. The check in extraction.words uses the exact starts and stops. No A digit occurs in another S₁ row.

Let B be all remaining coordinates in the parameterization, including the kernel coordinates. If the affine equations are C_A A+C_B B=c, further expose the value C_A A. Conditional on this label the two sides A,B are independent uniform affine sections. At least k−d−1024δ independent field words can be chosen by coordinate projection in A. The directions available from B on the original tape have codimension at most k+d there, since fixing A costs at most k additional measurements on the original affine setup leaf. This latter count is on the tape itself.

We also include arbitrary characters of the following variables.

1. The 24 prospective z₁ segments at this pair, each taken modulo 16, 256 or 4096 according to the desired radix-16 plane. For the high plane only the residue modulo 4096 is needed, even off passage under the stated integer extension. Eight of each plane are used. This costs 24·1024 binary log units. Each phase factors into an A-only part and a B-only part since the raw response is an integer linear combination of S₁ entries.
2. Any retained E₁ words of the chosen row t. Here also linearity in S₁ gives separation. All other retained E₁ words are B-only in this split.
3. A Fourier character of the h actual low-dimensional B₀ readings, used to expand the indicator. Its Hankel rank is at most T. No frequency count is needed for this expansion at a fixed β, since the sum of the absolute coefficients of the indicator is one.

Write F(A,B) for the resulting complex phase, of modulus one, and D(A) for the 11k digits of A. Then

    E_B |E_A F(A,B)|²
       ≤ E_{A,A'} | E_B χ( h₀·B + f_v(B) ) |,

where χ is the basic field character, A' is an independent copy on the same section, v=A−A', and h₀ is a linear function of D(A)−D(A') in the dual of the direction space of B. Coordinates on B in this formula mean its free affine coordinates. The functions f_v are arbitrary functions of B depending on v. To verify this, write U as the sum of a linear image of A and an affine image of B. In each product between U and the digits, subtract the phase at A' from that at A. A-only terms give a constant of modulus one. B-only terms cancel. The increment v times B digits gives f_v. The increment of A digits times the linear part of U in B gives h₀. This check applies equally to the exceptional B₀ characters. The additional separated phases introduce no new mixed term.

The map to h₀ has kernel dimension at most

    s = k + d + 11kT/256.

Indeed before restricting to B directions, the T₁ contribution on the 11k digits is injective. The tested functional of the t-th product is supported on a contiguous 128-word segment in the 2048 coefficients. In the perfect multiplication pairing it is a unit, since shifting or reversing this segment gives a polynomial of degree at most 127, which cannot vanish modulo either degree-1024 factor. Thus testing all setup directions reads an invertible linear transform in each affected big slot. Restricting directions loses at most k+d. The B₀ cross term changes this map by rank at most T per 256-word digit slot, since it is the Hankel transpose in the opposite direction on the same slots. The rank bound requires no disjointness between these maps.

For fixed v the squared moduli of the displayed inner character expectations sum to one over all h₀, by Parseval on the affine B coordinates. Thus, with Col the sum of squared atom probabilities,

    E_B |E_A F|² ≤ [q^(k−d_A) Col(h₀,v)]^(1/2),

where d_A is the actual codimension of the A section. This is Cauchy on the joint (h₀,v) distribution, using q^(k−d_A) possible differences. It is important that this bounds an RMS quantity. In particular it remains true if the left hand side is replaced by the squared L² norm of the conditional expectation given any B-only readings, by Jensen.

## Digit collision and carry ambiguity

On a single uniform field word the collision probability of the difference of two independent eleven-digit vectors is at most 2^−38.277. Extend four field words to the centered grid at cost (2³²/q)^4. For a uniform interval of length n, the difference collision is

    c(n) = Σ_{i=1−n}^{n−1} (n−|i|)² / n⁴.

The low digits give c(8)^10. Conditional on the four sets of low digits, the two top differences have translated triangular laws of length-four inputs. The probability they agree is at most c(4) by Cauchy. The resulting inequality is checked by integer powers. Keeping just the k−d_A free words therefore bounds the collision of the full digit difference by 2^(−38.277(k−d_A)).

Given v and h₀, there are at most 2^(8s/7) possible digit differences. Here is the counting proof. The fiber lies in an affine subspace of dimension at most s over the prime field. Reveal one entire word at a time. The dimensions b of the successive word projections of this subspace with the preceding words fixed sum to at most s. For a single word the eleven differences lie in [−7,7]. Their recombination is congruent to a fixed v coordinate, and as an integer has at most two lifts since both original representatives lie in an interval of length q. With one lift fixed, increasing radix order leaves at most two choices at a free coordinate. The lower differences already determine its residue modulo 8, and the interval has length 15. At a dependent coordinate there is at most one choice. Thus 2^(b+1) bounds the count and is at most 2^(8b/7) for b≥7.

For b≤6 all feasible difference vectors have real affine dimension at most b. Every order b+2 minor of their augmented matrix with a column of ones is zero modulo q. Its absolute value by Hadamard is at most (b+2)^((b+2)/2)·7^(b+1)<q. If the integer recombination is constant on this real affine span, the increasing-digit argument over the reals bounds the number by 2^b. Otherwise intersect with each of its two possible level hyperplanes. Each intersection has dimension at most b−1 and gives at most 2^(b−1) possibilities, also totaling at most 2^b. Dimension zero needs no split. Multiplying the resulting counts proves the fiber bound.

Cauchy on each fiber now yields

    Col(h₀,v) ≤ 2^(8s/7−38.277(k−d_A)).
    ‖E[F | B-only readings]‖₂ ≤ 2^−G,
    G = [6.277(k−d−1024δ)−8s/7]/4.

The same norm bound holds for the character times the actual indicator at β by its normalized Fourier expansion and the triangle inequality. The extra split label C_A A may be dropped by Jensen, since all estimates are uniform in it.

## Joint total variation

Work at one affine leaf for a fixed β. Form the subprobability on the target Y, the retained E₁ and the z₁ residues, restricted by the β indicator. Subtract its marginal on everything but Y times uniform Y. Only nonzero Y frequencies remain. Split these frequencies according to the chosen row t. This is an additive decomposition of signed measures. In each summand condition on the other E₁ readings under the unrestricted section law. These readings are B-only. Fourier-expand in Y, z₁ residues and just the retained E₁ words at t. The L¹ norm of the signed summand is bounded by the square root of the sum, over these frequencies, of the squared conditional coefficients averaged over the B-only readings. This is Cauchy and finite Parseval relative to the normalized uniform measure on the expanded coordinates. The conditional law of the B-only readings here comes from the affine leaf before applying the indicator, so there is no division by a small success probability.

Let n be the number of T₁ segments under comparison, m the number of segments still eligible for a nonzero frequency in this summand, and a the number of 128-word segments of E₁ retained at t. The logarithmic count of frequencies is at most

    24·1024 + 4096(m+a).

For an interior summand take m=n, and a=4 for whole E₁ rows, a=1 for the per-pair opening comparison. For an endpoint summand both endpoints occur at j=64…191. Here m=2 because all interior frequencies are zero, and a=0 since no E₁ cell in this pair reads either endpoint row. In the first line of the statement, if retaining the whole E₁ rows other than 65,109, use a=4 at an interior pivot. In other ranges any extra retained endpoint E₁ cells are B-only.

Thus after summing over β the margin for a summand in binary log units is

    G − 256T − (24·1024 + 4096(m+a))/2.

The script checks a margin above 1100 for each case and all j. The affine leaves have their original normalized probabilities at fixed β and need no additional count. There are at most 45 summands. Integrate the independently substituted B₀ coordinates. Returning to the original law changes the joint distribution and its marginal at total cost at most twice 2^−181 by the exterior proof. This gives the advertised variation estimate. Taking just the desired digits, then the pack, can only decrease variation.
