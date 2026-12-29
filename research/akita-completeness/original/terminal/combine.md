# Recombination removes affine tests at three levels

Use bias.md and the original coefficient experiment. The failure estimates in this note are joint, starting at each fixed admitted input and query. They avoid a test on the realized Z₃ or Z₄ rows. No assumption on the admission probability or the distribution of selected supports is needed for the estimates themselves.

## Result

Write Jₕ for the following condition on the first four rows of Xₕ. For each subset of twelve of their 512 physical coordinates, the corresponding projected column vectors have full affine span over the prime field. Let Fᵢ,Bᵢ,Vᵢ denote the three rank conditions from three.md or earlier.md, on the actual setup just before each respective reading. Then

    Pr[reach X₄, F₂,B₂,V₂ and not J₄] < 2⁻³⁷²,
    Pr[reach X₅, F₃,B₃,V₃ and not J₅] < 2⁻¹⁵³.

Jₕ suffices for the entire h-th calculation in bias.md. In fact, for a character on at most twelve opening output words, its prime-field linear functional is nonconstant on the Boolean vertices by Jₕ. Therefore the polynomial inside the trace cannot be constant. This is the only use of the affine span test in that calculation. Jₕ need not imply full rank over K.

Thus add the corresponding error above and drop the affine premise of bias.md in the L5 or terminal joint energy bound, provided the respective earlier rank hypotheses are kept. In particular for the terminal estimate from pair.md with C₅≤0, full T₄ rank and F₃,B₃,V₃, the restriction U₅≤1,710,000 costs less than .72·2⁻¹³⁸+2⁻¹⁵³ on the event that terminal energy reaches 36,624,205. With admission at least 1/40 at L5 the same bound applies with U₅≤1,820,000. These are joint tests. No new verifier or selection condition is applied. The uncovered U tails and earlier rank failures are not priced by 2⁻¹³⁸ here.

## Recovering the linear response

Put b=32 for h=4 and b=64 for h=5, and let m=128 or 64 respectively. The first four rows of Xₕ have 2m columns each, all the packed balanced digits of the preceding response z. Columns 2j and 2j+1 in row r, with indices from zero, are the packed low and high vectors at response position c=mr+j. On success,

    Xₕ[r,2j]+b Xₕ[r,2j+1] = P z[c],

where P is the linear cell transformation Stock.pack. The equality follows from Stock.admits in original/StockSampler.lean and Stock.representative, Stock.digit in original/StockSource.lean. The two intervals are [−528,495] and [−2080,2015] exactly. If all original columns lie in one affine hyperplane after projection, then these recombinations lie in the hyperplane with the same nonzero functional and with right side multiplied by 1+b. We therefore bound the probability of deficient span of the recombinations. Unlike a single digit, they depend linearly on the preceding source cells.

A donor in response row i enters the recombination through P Cᵢ P, where Cᵢ is multiplication by the selected negacyclic mask in degree 128. This matrix is invertible over the prime field. The two-coordinate blocks of P have determinant ±2 and the remaining coordinates are singletons up to permutation. For Cᵢ, the prime p=2³²−99 is 5 modulo 8 and has order 64 modulo 256. All roots of X¹²⁸+1 have order 256, so the two factors X⁶⁴±ι, with ι²=−1 in the prime field, have degree 64 and are irreducible by the Frobenius orbit. Divisibility by either factor would require each coefficient pair x,y separated by 64 to satisfy x±ιy=0. Then x²+y²=0 modulo p. Since x,y belong to {−1,0,1}, both must vanish. The mask has weight 31, a contradiction. At h=3 of Stock.masks all 129-bit proposals use a colex rank smaller than 2⁹⁸<binom(128,31). At h=4 the filter requires a valid rank. Neither law needs to be uniform on the whole shell.

## The exposure

For the necessary recombination failure event use a union bound over the preceding 4096 proposed attempts and then omit success. In a proposal that returned masks freeze those masks before integrating any earlier setup measurements. Pool failure gives no contribution. The preceding proposal array is independent of the setup and all earlier states. In particular we do not condition the mask law on passage. The same adaptive order as three.md and earlier.md, integrating V then B then F, allows independent full grids with density cost η^(128N+768), where N=300 at h=4 and N=96 at h=5. Freeze the entire binary suffix in the comparison. Uniform rank is required only on its original measurement fiber. Later rank-test indicators are discarded after using the associated density bounds. The already fixed rows and openings from earlier levels give translations.

Use j=0,…,127 for h=4 and j=0,…,60 for h=5. For each j and each r=0,…,3 choose one raw donor cell i at position i mod (4m)=mr+j. At h=4 use T₂ cells [3312,5712) with independent radix-16 digits, for example the complete row 7. At h=5 use T₃ cells [1108,1780) with six independent radix-32 low planes and a top depending only on those planes and its lift choice. Require the top index

    i′=i+6−((i−1108) mod 7)

to satisfy i′ mod 64 > j. This implies i is a low plane. The enumeration in combine.py verifies a donor for every r,j, all distinct. A top at a residue 61,62 or 63 is unused; every other affected top occurs later. Freeze all nondonor low digits and the independent lift indices for the top planes. Do not freeze the top values. Expose columns in increasing j. Earlier recombinations do not see any not-yet-exposed donor; a currently exposed donor cannot enter its own recombination through a top plane.

At each step the concatenation of all four recombinations is consequently a translation of a block diagonal invertible map on four independent 128-digit donors. Given a fixed twelve-coordinate projection and an affine subspace of codimension t in it, the conditional probability of landing there is ≤a⁻ᵗ with a=16 or 32. The map onto the twelve chosen coordinates has full row rank, hence any t independent scalar equations have t pivots among the donors. After fixing all nonpivots at most one tuple of pivot values works.

## Counting failures

Write M for the number of sampled columns, 128 or 61. After the first sample the projected affine span has dimension zero. After every further sample it can increase by at most one. Failure to fill dimension twelve requires at least M−12 stalls. Group the first M−12 stalls by the current codimension t=12,…,1. Once their counts are specified their order and intervening increases are forced up to that last stall. Charge each increase at probability one and each stall at a⁻ᵗ, and extract a factor a^{−(M−12)}. The count for t=1 is fixed by the others. Extending the remaining geometric sums and adding one harmless factor, the price including selection and the union over projections is at most

    4096 η^(128N+768) binom(512,12) a^{−(M−12)}
        ∏_{t=1}^{12} (1−a⁻ᵗ)⁻¹.

Run python3 -B combine.py beside law.py. All prices are checked by rational inequalities.

## X₃ under one entire earlier donor block

There is a corresponding result for the six Z₂-fed rows of X₃. Define J₃ exactly as above with 768 physical coordinates, six rows and 512 columns. Use **one** complete donor block of X₂ available by the comparison of ../rank/donor.md, or by ../rank/family.md on its stated input family. More generally the needed hypothesis is that the nonnegative expectation on arrival at X₂, after removing a joint exception of cost ε for events bounded by one, admits the following upper comparison. With the other X₂ entries frozen, one whole donor row of 1024 cells has independent uniform digits on [−8,7] before packing, with density multiplier at most two. The L2 proposal table must remain independent, and the donor row may be chosen from the earlier frozen data. The cited comparisons meet these conditions under their own hypotheses, even if they provide more rows, by integrating or fixing unused cells on the comparison grid. No extra rank hypothesis concerning A₁, B₁, D₁ or the compression suffix is added here.

Then

    Pr[reach X₃ with these earlier tests and not J₃] < ε + 2⁻⁵³⁰.

In particular the exceptional costs from the two cited results can be taken as 2⁻¹⁵² and 2⁻¹⁵¹ respectively. Count such an exception only once when using the **same** good comparison for multiple events. This rank estimate imposes no condition on T₂. A T₂ or later test can be dropped as an indicator for this estimate. It must not be held fixed while varying a T₁ donor. The exceptional cost ε is charged before taking the union over the 4096 L2 proposals.

### Triple alignment

Fix the projected set I of twelve coordinates, and a row r in {0,…,5} contributing a nonzero coefficient to a failed affine equation. Write k for the number of coordinates of I in r, so 1≤k≤12. The X₃ cell at row r and column j uses the response position floor((512r+j)/3), with plane (512r+j) mod 3 by Stock.l3_layout and Stock.decompose. Use each j in [0,510) with j≡r mod 3. Since 512≡−1 modulo three, there are 170 disjoint triples j,j+1,j+2, each from a single response position c=(512r+j)/3 on row r. Write D for these 170 values of c. All cells of a position in D lie in row r. No other row can read a position in D, including at the end of a row.

Multiply each triple of the hypothesized affine equations by the weights 1,16,256 and add. These weights are applied to the **full projected vector**, even though the other rows need not be aligned. The right side stays a constant. On every pass the contribution from row r consists of the corresponding k coordinates of P z₂[c] by the exact L2 interval [−2184,1911]. The remaining coordinates are fixed if all donor columns outside D are fixed. Thus on the comparison grid one can use the following necessary linear test after removing the L2 pass predicate. For row r use the integer linear response z₂ with the prescribed mask. In all other rows form the actual balanced response digits for the prescribed mask, which can depend on frozen cells but do not involve any donor in D. This test is meaningful even on prospective proposals that do not pass. It agrees with the combined equations on the joint event being bounded.

### Eliminating the fixed columns

Make a 170-row matrix with the k row-r coordinates in a block A and the other 12−k coordinates and a constant column in B. The block B is fixed. The rows of A are independent translations of a k-coordinate projection of P C P applied to the fresh donor inputs, one for each c in D, where C is the L2 mask on the chosen donor. The same invertibility argument applies since the 129-bit colex prefix has valid rank. A failed equation with a nonzero row-r coefficient implies

    A v + B w = 0    for some v≠0.

Put d=rank B≤13−k. Take d independent rows of B and expose the corresponding rows of A. For each remaining row subtract a fixed linear combination of these d pivot rows to zero out its B entries. The resulting 170−d rows in A remain independent translations with the same codimension bounds 16⁻ᵗ. Their linear span must be proper for the equation to hold. Starting from dimension zero, this requires at least

    170−d−(k−1) ≥ 158

stalls. Counting as above, summing over r and I, over the prescribed proposal indices, and including the density, the extra probability is at most

    2·4096·6 binom(768,12) 16⁻¹⁵⁸ ∏_{t=1}^{12}(1−16⁻ᵗ)⁻¹ < 2⁻⁵³⁰.

The comparison is used for the event of existence of a selected failed test, which is bounded by one. Only within its good-grid expectation are the unions applied. This order avoids replicating earlier exceptions. The script checks the alignment, all exclusions of D from other rows, and the price.

As for J₄ and J₅, J₃ suffices for the full h=3 endpoint argument of bias.md, including the .000200 choices. In an estimate starting before T₁, charge this failure separately and omit the original affine premise on X₃. In a theorem on arbitrary pre-T₂ leaves without a donor comparison the original affine premise is still an available alternative.
