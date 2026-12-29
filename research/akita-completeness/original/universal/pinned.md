# A local test that fails for every root mask

This example separates two sufficient tests for the unmodified [Stock.native](../StockSource.lean) experiment. It gives no lower bound on failure of the prover.

Start from the zero query and the unit and monomial columns of [root.md](../rank/root.md), with the monomials in block zero. Also put 1 in block zero at columns 1451 through 1488. Use the following eight entries, again in block zero at polynomial degree zero, and fill every remaining unspecified entry with zero.

| Column | 44 | 87 | 129 | 172 | 214 | 257 | 300 | 342 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Digit | 1 | 8 | 1 | −64 | 1 | 8 | 8 | 8 |

These are native base-128 digits. Within each group of five their weighted sum in any scalar coordinate has absolute value at most 128⁴ + 64(1+128+128²+128³), below q/2. All entries of magnitude greater than one occur below position four. The ordinary zero opening is unchanged, since the first five columns are zero. Both strong root tests hold for every passing root proposal. The root matrix is of full row rank on both signs.

## Failure of the raw test

The six response planes of column c map to entries 256t+j=6c+d of F. For a singleton of amplitude 1, 8 or −64 only plane d=0,1 or 2 is nonzero. Its coefficients are those of the expanded mask of block zero, possibly negated. This holds for both signs and for mask coefficients of magnitude two. The eight chosen columns occupy eight different rows t in 1 through 32 and exactly the positions P={4,…,11}. Each of these rows has just its one nonzero entry, a unit by the short mask argument of [native_shape.md](native_shape.md). The rest of the construction starts in row 34.

In the raw test for row 29, band 0, [shape.py](shape.py) must take W=P. Its C is disjoint from P. The rank increment on either sign is eight for every mask. The failure thus cannot be priced as a rare event over proposals, even assuming full native row rank and both strong root tests.

## Recovery without a change to the proof

Use the alternate W,C in [recovery.md](recovery.md). Every W avoids P, so it suffices that the 26 remaining possibly nonzero rows 34 through 59 have rank at least 25 on C **outside P**. Their span may then lose at most one dimension in covering W. On these rows the 47 monomials and every unit or extra constant occupy just their radix-8 plane zero. The two rows 34 and 35 are fixed given the first mask, have disjoint column supports, and have unit entries wherever occupied.

For each call [pinned.py](pinned.py) chooses distinct columns in C outside P, one per row. In rows 36 through 59 use the unit-column masks of blocks 1 through 1023, skipping column 1536 of the native input. Each of the 24 chosen masks occurs in that single matrix position. In the determinant the product of these variables has the nonzero coefficient given by the two fixed pivots. The polynomial is multiaffine in the 24 variables. Rank below 25 forces every first derivative to vanish by the cofactor formula. The multiplicity count of native_shape.md gives joint cost at most

    4096 · 2 · 84 · choose(24,2) · 2⁻²⁵⁶ < 2⁻²²⁸.

In particular the image comparison of recovery.md holds on this family with just this additional exception. The [L3 estimate](reserve.md) still requires its Gram bounds. The existence of a successful choice of positions here does not show one exists for every input.
