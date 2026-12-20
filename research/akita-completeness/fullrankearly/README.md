# A static test for the early and late T1 products

Use the [ideal honest law](../carry/argument.md#probability-model) with one shared uniform tape, the fixed admitted root and ordinary query, and the [corrected](../reference/model.py) 73,231-byte schedule. All indices start at zero. No test here is run by the prover.

For the 1,024 by 2,560 root digit matrix M, require rank 1,024 on columns 1,408 through 2,559 in both large fields. A weaker option is given below. Choose one of three tests before setup. For O use the specified rows of the **known** S1 matrix assembled from the root partials E0. The early test below concerns the 60 response rows together with O.

| O | Jointly uniform T1 rows on the comparison fiber | Full S2 blocks among 16 through 28 |
|---|---|---|
| Empty | 0–59 and 65–108 | 16–21 and 24–28 |
| Row 60 | 0–60 and 65–108 | 16–22 and 24–28 |
| Rows 60–64 | 0–108 | 16–28 |

The selected joint mass of reaching L2 and missing the indicated rank bound is below **2^-94** on each certified input. The explicit rank-1,024 example below improves this to **2^-122**. The first row of the table has no condition on the ordinary query. The two larger tests use that query to compute E0. The comparison is on the original proposal, with unrelated stops removed for nonnegative upper bounds. It does not assert uniformity given a selected history.

## Early test

Use the [two CRT factors and short slots](../retained/argument.md#scope). For each factor choose a nonsingular square minor on O, using the empty one if O is empty. Choose an order of the response rows and one further distinct column per step. Adjoin one row and its chosen column to the preceding square. At each step use either of these rules, checked on the input before drawing masks.

* **Triangular.** On every passing draw the new column is zero on earlier rows or the new row is zero on earlier columns, and its diagonal is a nonzero digit slot. Structural zeros and a single unopposed lane of a nonzero mask suffice, as in the example below.
* **Fresh measurement.** The new diagonal slot is the low digit of a response at root column c. Use one or five designated masks. With one mask, its root entry at every other response slot of this enlarged square is zero modulo the relevant digit modulus. Its entry at c has a lane modulo 32 with odd coefficient sum. With five masks use the affine congruences and binary rank test below.

For an S1 response slot in row x and column j write 256x+j=6b+u with 0≤u<6. Its digit modulus is 8^(u+1). In the five-mask version label the selected rows by t=-2,-1,0,1,2. At every other response slot require their root entries in column b to have the form A+tB coefficientwise modulo its digit modulus, with the same A,B for these five rows. At c, form the 34 by 5 binary matrix whose t column starts with 1 and t mod 2, followed by the parity of the coefficient sum on each of the 32 lanes of the root entry. Require rank five. In both versions the other slots include any higher digit of c in the square. Only the E0 **rows** need no congruence. In particular a column chosen for the opening minor may still contain response slots requiring a check.

Here is the [five-mask argument](../maskrank/fixed.md#probability-on-the-honest-draws) applied to this enlarged square. On a first failure the preceding minor is nonsingular, so the projected diagonal is uniquely determined by the other entries. It determines its entire short slot by the sum-of-two-squares argument. Fix masks outside the chosen set. With five record the integer sums of the chosen masks and of their multiples by t. The two summaries fix every other response slot on a pass, by the congruences and the bound 1024·51·64 < q/2 before reducing the integer response. With one mask no summary is needed. The diagonal fixes the last measurement modulo eight. In the ring over the binary field on the mask variable Y, Y^64+1=(Y+1)^64. A nonzero kernel vector would, on taking the least order at Y+1, give a nonzero kernel of the binary test at Y=1. This also proves the one-mask version. Lifting three times by division by two determines the mask coefficients modulo eight and hence exactly since differences lie in [-4,4].

A [raw mask](../refs/stream.rs#L10) has 2^128 equiprobable possibilities. There are at most 341^64 possible pairs of summaries, by enumerating five integers in [-2,2] separately at each site. The probability of passing L0 and first failing at a given step and sign is at most 341^64/2^640, or 2^-128 with one mask. This counts original proposals without conditioning on a pass. Different steps can reuse masks. The union has at most 120 terms.

## Adding the remaining rows

Expose all T0 labels that touch earlier rows before testing S1 row r, for r=65 through 108. The previous span on each sign now has dimension at most r. Include even the rows omitted from O. A T0 image i uses eleven slots starting at 16768+11i. Let I be the labels wholly in row r, and h the sum of the ranks their M rows add over all earlier exposed labels in the two CRT fields. These choices use only addresses and the input.

Conditional on the earlier T0 images, each possible tuple on I has probability q^(-1024h). If the new row lies in the previous span on either specified sign, the projection on these slots is determined by at most r pivot slots in that projection. Each projected slot has at most 8^2048 choices. On this short alphabet the sign projection is injective, and all eleven slots recover the corresponding T0 image. Thus the conditional failure probability for this sign is at most

    8^(2048r) q^(-1024h).

This count ignores all incomplete labels in the new row. In particular it needs no independence from those labels. The full tail hypothesis makes h=2|I|, with 11 whole images at row 65 and at least 22 in each later row. In fact the sufficient condition is just **32h > 6r**. Since h≤46, rounding q=2^32−99 down from 2^32 costs less than a factor two in the bound. Each test costs less than 2^-1023. There are 88 tests. On the good branch every row 65 through 108 adds a dimension over all earlier rows on both signs.

For the final comparison observe T0 and the independent coins only. The tape in columns 0 through 255 is jointly uniform since changes there can be compensated on the tail, separately in each CRT field. All S1 entries through row 108 are fixed on this fiber. The [nonlinear suffix](../moving/history.hpp#L145) starts only in row 109. Thus the table follows by equal fiber sizes for linear surjections. The later products 65 through 108 are also independent of the full vector of earlier T1 values on that fiber, even if that vector has relations. Each omitted row among 60 through 64 is individually zero or individually uniform, since any nonzero short entry is a unit. This last marginal assertion supplies no independence between omitted rows and the response products.

The full tail hypothesis can therefore be replaced throughout by the displayed inequalities on h and the requirement that deleting columns 0 through 255 of M preserves its rank separately on each sign. Rank preservation is exactly the compensation property used here. For the price take the [first-pass factor](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once on nonnegative raw charges. In particular

    (251/250)(120·341^64/2^640 + 88·2^-1023) < 2^-94.

## A root with an explicit identity submatrix up to row operations

Use the indeterminate X of the large ring. Let c_r=43r+5 for r=0 through 59. Assign a distinct tail column t_i to each root row. For i=1 through 27 set t_i=c_(32+i). For the remaining rows 0,28,…,1023 in order take the first unused columns at or above 1,408 excluding the c_r. In particular t_0=1408. Form M by adding these three lists to zero.

1. Place 1 at every (i,t_i).
2. At (0,c_r) add V_r, the sum over l=0,1,2,3 of X raised to 32((4r+l) mod 64)+4+l.
3. Put 1 at (i,0) for i in {112,312,504,704,904}.

The assigned tail submatrix has diagonal ones with extra entries in row zero only. Its determinant is one in row order. The coefficient table is obtained by combining successive groups of five digits in base 128. No two entries of one group in the same row use the same exponent. Thus each nonzero word is one of 1,128,…,128^4, inside the centered interval, and digitization recovers M. There are 1,269 nonzero words in 2^30 positions.

Let m_i be the length-64 mask at row i, embedded by X^32. At each c_r, m_0 V_r supplies one signed negacyclic shift of m_0 in each lane 4 through 7. The tail singleton can contribute only to lane zero. Elsewhere only lane zero can occur. At column zero at most five masks sum. The largest absolute coefficient there is at most ten and elsewhere at most two. Hence the [L0 response](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) always fits. Only the low plane is used outside column zero. All lanes 16 through 31 vanish. The 31 unit and ten double coefficients guarantee m_0 is nonzero.

For the zero ordinary query, the partials read only root position zero and residue zero modulo 32. The five entries in list 3 give exactly one unit slot each, at columns 154,173,181,200,219 in S1 rows 60 through 64 respectively. Indeed their slot offsets from 15,360 are 11i/8 with zero remainder. This supplies either required opening minor. For the empty O any ordinary query works.

Use the response rows in natural order, with columns j_r=30+2r. Then 256r+j_r=6c_r. Through row 32 the tail has not begun, and no other chosen column in that row is active. The V_r shifts give a nonzero diagonal. For rows 33 through 59 the mask at i=r−32 occurs only at c_r, and the leading square has no higher digit of that column. Its unit measurement proves the one-mask rule. The selected failure bound is therefore

    (251/250)(54·2^-128 + 88·2^-1023) < 2^-122.

## Which channels are covered

Use the [13-block layout](../middlecost/signed.md#a-single-fiber-for-t1-rows-0-through-108) and the [two groups of masks](../jointcost/masks.md#two-sets-of-masks). At column j and plane d=0,1,2 the pair in block b uses cells at absolute offsets 1024b+v and 1024b+v+512, where v=171(j−d) mod 512. Subtract 15,808 and divide by 128 to get a T1 row and cell remainder a. Its half of 128 words is 2 floor(a/16)+(a mod 2) and its digit is floor(a/2) mod 8. The 52 low and middle cells in blocks 16 through 28 use disjoint word sets. All 78 cells including the high plane have different triples of row, half and digit. For a comparison on at most 56 disjoint word sets the combined selection and grid density is below 201/200.

Omitting block 23 leaves twelve blocks, with just one possible use of T1[60] and no use of T1[61..67]. This exception is the second channel of block 22 at v≥448. Exactly 64 columns have this exception on each plane and the three sets are disjoint. Without an opening minor the 52-cell statement therefore restricts to 48 low and middle cells in 384 columns and to 44 in the other 128 by omitting block 22 as well. When only the high plane hits row 60, its separate high calculation still needs the marginal or another comparison. No assertion about the joint high law with row 60 follows from the empty-O test.

Run `python3 -B check.py` here for the [arithmetic](check.log). The replay checks the schedule, the sample coefficient reconstruction, its pivot locations and mask supports, the whole-label counts, charge inequalities and all 512 channel layouts. The affine-fiber and counting arguments above are written proofs.
