# Response images by resampling prospective masks

Use the original ideal setup of [Challenge.lean](../Challenge.lean), any fixed input and ordinary query, and any returned root proposal. The following comparisons require no tail lift or independence of any specified packets. They can use the ranks of *partial* native readings alone. Zero rows are filled with zeros. Each comparison dominates nonnegative tests of the indicated products on the reached measure by the uniform field product law on the active case or zero on the other case, with common exceptional mass below 2⁻¹⁶¹ and factor at most 1.000000002. For a test of whole-plane energies increasing in each argument one can simply fill zeros with uniform products. No law across different lists is asserted. See [resample.py](resample.py).

For each X₂ response row r in {0,…,5,10,11} let C be the columns c of X₁ where at least one of the slots 3c,3c+1,3c+2 occurs among the 64 slots of r, and F the columns with all three slots. Use T consisting of exactly the 256-word groups of native products that contribute any digit to X₁ in columns C. Its scalar rank D is at most 190464. A single list of b bands chosen by the input alone in this row suffices under the corresponding lower bound on D.

    r                 b=1     b=2     b=3      b=4
    0,2,3,5,11        68604   80110   100817   149135
    1,4,10            86383   100677  126417   186472

A stronger test is given below, including for smaller ranks. The displayed tests leave arbitrary low ranks open.

## Dual counts with partial observations

Write W for the scalar row space of T in ordinary dot-product coordinates, and R for simultaneous negacyclic shift by 64 in the 2048-word big slots. Use the enlarged space W′=W+RW of dimension D′. Every native output word is a shift of its first word with wrapping signs. The selected groups fit into intervals on each packet's 2048-cycle. Each gap following a selected group adds at most 64 dimensions, so D′≤D+72·64. Also D′≤5D/4 because W is the sum of the 256 successive unit shifts of the space of first group words. The successive dimension gains in such a sum are nonincreasing by translation.

Select b of the ten 64-slot bands by minimum dimension drop, deleting each choice from W′ by projection before continuing. At each step the drops across the remaining bands sum to at most D′, by disjoint support. Each chosen band thus loses at most a=⌊D′/(11−b)⌋. The actual directions preserve T and all earlier selected bands, so their annihilator on the chosen band is the space in the corresponding projection of W supported on this band alone. Call it L. It has dimension ≤a, and L+RL is contained in the corresponding supported part of the projected W′ since the projections commute with R.

For either small sign the subspace V of pure sign vectors on all 128-word cells satisfies V∩RV=0. Indeed its successive 64-word blocks in each cell are v,±ιv for a fixed square root ι of −1. Belonging to both spaces would force successive first blocks to be negatives of each other up to negacyclic wrapping, impossible around sixteen cells. Thus dim(L∩V)≤a/2. A failure of rank at a nonzero X₂ multiplier means some nonzero output dual pulls back into L. At a fixed dual on both small signs the pullback is invertible cell by cell. Unpacking gives at most 16ᵃ logical arrays by scalar pivots. For a single sign, use L∩V and the [one-sign unpacking](suffixrows.md). Each scalar pivot on the unpacked sign determines a pair of radix-16 digits and has at most 256 choices. Thus the number of possible bad multipliers on this band, including all duals, is at most

    16ᵃ(q¹²⁸+2q⁶⁴) < 2ᴷ,      K = 4a+4097.

The list is fixed before T and the prospective L1 draw. On success one integrates the uniform outputs on affine fibers through T, using the selected order. At fixed T and masks the multiplier is fixed since C never sees the varying root suffix. L1 passage need only be retained until using its implication in the count below.

## Prior mass of a bad list

For c<128 the native slots in X₁ are in rows 66 through 109, otherwise 65 through 108. Each C is on just one side. All other source entries in C are fixed. Fix any nonempty subset J of the 44 native-contributing rows, s=|J|. Take the logical raw digits in these rows on F as an array A. Let 2⁻ᴴ be an upper bound on its largest atom on the original setup. Let 2ᴸ bound the number of possibilities in any one of its rows. One may use L=6144|F|. If

    H − L − s(K+171) ≥ 170

then the rank exception on the chosen band jointly with L1 passage has mass at most 2·2⁻¹⁷⁰ before the first-pass factor.

Indeed fix the masks outside J. At each setup let p be the probability of the bad passing event over the remaining prospective masks. On p≥2⁻¹⁷⁰, s independent repetitions on this same setup give s bad passing arrays with probability ≥2⁻¹⁷¹ˢ even when also requiring the s mask vectors on J to be affinely independent over one fixed big sign field. To see this, after i successful vectors with 1≤i<s, their affine span has codimension ≥2. It costs at most 2⁻²⁵⁸ to hit it by two pivot masks, since the expanded masks project injectively to this field by [grouped.md](grouped.md) and have atom 2⁻¹²⁹. This independent repetition is only an averaging argument.

Reverse the order and fix the prospective repetitions first. There are at most 2^(sK) candidate arrays of bad multipliers. Undo packing and recompose the responses on F using 1,16,256. This is valid on a pass by [StockSampler.lean](../StockSampler.lean). Subtract the first response from the others in the chosen big sign field. Terms from outside J cancel, even though their raw digits can depend on the setup. In each column one obtains s−1 independent equations on the s projected raw slots, with the same pivot columns in the mask matrix throughout F. Specifying the one unresolved row of A therefore determines the whole array, by injection of short slots into a big sign. The probability is at most 2^(sK+L−H). Dividing by the preceding repetition bound and adding the p<2⁻¹⁷⁰ branch proves the claim.

For H one may give each scalar native reading weight equal to three per lower digit and two per top digit occurring in A. Use any independent set of these readings. Its field words are uniform. On the centered 32-bit grid the lower digits are independent eight-way letters and the top is a translated uniform four-way choice given these lowers, so the weights add, minus one bit for grid density. For the table take all 44 rows and any D pivots of T. Charge all missing bits even at nonpivots. Thus H=32D−1−loss, with loss respectively 589824 or 851968 as checked by the layout. The script evaluates the inequalities, including truncation at each integer. A union over eight rows and ten bands and the [first-pass bound](../../carry/argument.md) fits the stated common budget. The earlier stopping and later selection indicators can be discarded after using their required implications.
