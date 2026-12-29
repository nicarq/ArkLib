# Finishing the exterior with one delayed row

This replaces the projection condition of outerlate.md. Use the same earlier comparisons through the two first L3 compression outputs as in prefix.md. In addition to the earlier ranks, use the following restricted exterior conclusion before T₃ values are observed.

With the first 1024 ordinary cells fixed, on the earlier kernel through T₂, require joint surjectivity of the first B₂ output and the T₃ products in bands 2 through 7 **except the six copies of row 7**, even holding the following positions fixed. Require also the ability to prescribe those positions while preserving these readings.

* Within T₄ bands 4,5,6 take all ordinary positions W of local big slots 5,7,12.
* Take big slots 96 and 102.
* In each T₃ band 2 through 7 take local offsets 432,…,438.

The lists are disjoint. The first two are all within T₃ bands 2 and 3. They need not be independent of the incoming setup if a previous rank claim has failed. The second B₂ correction beyond 4096 is reserved for the very end as in next_rank.md.

Under this preceding conclusion, the exterior requirement of prefix.md holds outside added mass below 2⁻¹⁹⁰. Apply lastbands.py. The observation order is unchanged. Delaying a row means postponing the proof of simultaneous linear rank. Its actual value is still revealed with the other T₃ values.

## Several fresh multipliers in one test

At one local position let m be the number of bands and r the number of rows. Start from any subspace K of dual tuples, initially of dimension 128mr. On the m active setup cells use arbitrary increments, lifting to preserve earlier equations. Earlier tests keep all still-needed positions fixed, so such an earlier rank permits the new lifts. For the current test one obtains

    Dv + Σᵢ M(xᵢ)πᵢv = 0,    v∈K,

where πᵢ extracts the m functionals of row i, M is transpose multiplication on m copies and xᵢ is that row's new packed cell. The fixed part and K must not use the current pivots. Distinct short cells give invertible differences by the two-sign argument of fullrank.md. With all but one cell fixed, the intersection of surviving subspaces for two distinct values of xᵢ is their common part with πᵢv=0. Thus at most one value gives a surviving subspace K′ with dim πᵢK′ greater than dim K−dim K′. This is the scalar lemma of halving.md. Union over i. Since the projections together distinguish vectors, except at these atom events

    dim K′ ≤ floor(r dim K/(r+1)).

For final positions after the contraction steps, count the ≤q^d remaining candidates at dimension d. For each nonzero candidate choose a row with nonzero projection. Once other cells are fixed the equation determines at most one value of its new cell, so the cost is the product of the corresponding atom bounds. The orientations of the lifts can always use a fixed linear rule depending only on the earlier equations on the allowed directions. Indicators giving their existence are discarded by implication. After a rank proof the remaining untested positions stay free since its test directions were zero there.

## The Z₃ rows and row 7 of T₃

Use the T₂ digit comparison with auxiliary binary readings fixed. For each prospective L3 tuple take the 19 even offsets Z of lastbands.py. At each j vary a fresh Y₂ digit in S₃ row 7 at each of the four columns c=128r+j/2, r=0,…,3. Only the low plane is tested, with high partners held fixed. These 76 columns are distinct. They affect no earlier T₃ product under the delayed order. The first B₂ multiplier sees each at 512·7+c−3312 below 1024, so this variation also disappears from the earlier equations. The other B₂ output is corrected far away. Use only these 19 offsets in each band for the 12 simultaneous Z₃ additions, lifting with zero on all other listed positions, including the later T₃ slots. On passage the low plane agrees with the balanced residue of the integer response modulo 32. Define it that way off passage. This gives independent atoms at most 2⁻⁵¹² as in prefix.md. Sixteen contraction steps leave at most 41 dimensions. Three final tests cost ≤2^(32·41−3·512) after the candidate count.

Now add the six T₃ products of row 7. Use the seven fresh Y₂ digits in that same row at columns c=432,…,438. They affect Z₃ only at local offsets (2c mod 256) and the following high partners. All lie in local big slot 6. In T₄ bands 4 and 5 these are fixed singleton slots 70 and 86. In band 6 they are in big slot 102, held fixed. Thus the restricted earlier map uses none of the seven digits. The first B₂ multiplier again sees them only in the prefix. Five halvings leave at most 24 dimensions, and two final tests cost ≤2^(32·24−2·512). Union both bounds over all 4096 prospective L3 tuples. This proof uses the untouched order of passing proposals and the exact support law, without any claim of conditional freshness on passage.

## The remaining T₄ rows

Now return to the actual T₃ observation and apply the full T₃ comparison, with the auxiliary binary grids as in prefix.md. Earlier corrections and this stage's initial rank concern only data before observing T₃. Remove all later indicators before pricing the preceding Z₃ and row-7 failures.

Add rows 4 through 6 simultaneously at the 14 offsets Y in the script. Their raw indices are 256r+j−1108. All are fresh cells of Y₃. The three bands use the same cell in each copy. No tested direction touches the remaining reserved positions, so later cells are absent from the coefficients needed earlier. Use ten contraction tests. In bounding a single exceptional step for one row and a lower pivot, compare its one linked top to the independent five-choice grid before freezing the other digits. The comparison costs below 2⁴² and the atom is at most 2⁻⁶⁴⁰ by short injectivity. For a top pivot itself fix all lower digits. Its atom is at most 2⁻²⁵⁶ because each word has four choices. These are separate estimates for individual failures, not repeated changes of law along a conditioned path. The surviving dimension is at most 63. At the final four offsets all rows use lower digits. For each candidate choose a row with nonzero projection. There are only three possible row choices, and in each case one can compare just that row's at most four linked tops before freezing all other data. More explicitly, on the original grid sum over candidates partitioned according to the first nonzero row. For each row integrate only the pivots in that row and charge the top comparison for that row. A factor three in the checker covers this partition. The resulting bound before this factor is 2^(32·63−4(640−42)).

Add row 7 of T₄ on the ten offsets B, all below 180. They read independent packed binary cells of the auxiliary grid, disjoint from the twelve binary cells in row 6. Each atom is at most 2⁻¹²⁸. Use seven halving attempts. Two or more failures have total cost at most binom(7,2)2⁻²⁵⁶ by successive conditioning. Six successful halvings leave dimension at most six. Three final binary tests suffice.

## The second B₃ product

Use the five offsets D within T₄ band 4. In the second B₃ input they use the unpacked cells Y₃[352+j]. Their only effects on the preceding T₄ rows are at local offsets 4 to 8 in row 6. Those positions are in the fixed singleton slots 64 and 80 and the still withheld big slot 96. Thus the earlier restricted equations do not use these raw cells. Use the single-step top and lower atom estimates above. Four halvings leave dimension at most eight. The last cell is a lower pivot and costs at most 2^(32·8−640+42). This finishes the joint exterior rank. The checker applies the factor two covering the grid densities separately to each charge.
