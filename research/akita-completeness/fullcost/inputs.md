# Inputs and openings for the full response estimate

Use the [fixed honest ideal experiment](../historymass/README.md#experiment). The tests below are sufficient conditions on the proof of the estimate. The sampler does not check them. The table consists of root digits M, each a short polynomial in $R_{2048}$ over $F=\mathbb F_q$, $q=2^{32}-99$. All row and column indices start at zero.

## Conditions before selecting a proposal

1. Require [tail rank preservation and combined deficit at most 47](../repairclass/README.md) for the group comparisons.
2. For each $0\le c<256$ collect the labels i with $256r+c=16768+11i+u$ for $0\le u<11$. There are 44 distinct labels. Require their M rows to have rank 44 on each large factor. For every $65\le r\le108$ also require [the whole-label gain](../fullrankearly/README.md#adding-the-remaining-rows) $32h>6r$. Full row rank on the tail suffices for both conditions.
3. For a prospective passing L0 mask tuple require the 60 response rows of $S_1$ together with the chosen E0 rows to have full row rank on both factors. The three choices are no E0 rows, row 60, or rows 60 through 64. The [static test](../fullrankearly/README.md#early-test) suffices. Also require the following witness for the first two opening blocks.
4. In each set $I=\{0,\ldots,31\}$ and $I=\{32,\ldots,59\}$ use the [raw E1 polynomials](../jointcost/normals.md#a-short-integer-normal) $W_b$ with values in $K^{128}$, $K=\mathbb F_{q^4}$. Take differences $W_b-W_{b'}$ within I evaluated at common points. The span over K **across evaluations** must be all of $K^{128}$. Alternatively, if all these rows vanish at odd logical positions as polynomials, the span need only be the 64 even positions. These conditions can be checked separately in the two sets.

For conditions 3 and 4 one can instead bound the mass of a pass and a failed condition. Allow $2^{-94}$ selected mass for [the static rank proof](../fullrankearly/README.md), including the gains of condition 2. Allow another $2^{-60}$ selected mass for any additional failures of 3 or 4. For example a joint raw bound of $2^{-64}$ fits after multiplying by $251/250$. Use the whole-label proof also when the early rank has a separate certificate. Its 88 tests alone cost less than $2^{-94}$ after selection. All exceptional events are priced on the original experiment. The test does not assume uniformity conditional on the later passes.

For the **even** improvement in the price table, require in addition that all E1 partials from rows 0 through 59 vanish at odd logical positions. It suffices that the root polynomials have no coefficient in lanes 16 through 31 modulo 32. Multiplication by the L0 mask of stride 32 and scalar digitization preserve this condition. An input can use the general price with either kind of witness.

## Opening moments

The [four-coordinate argument](../jointcost/normals.md) uses integer normals before exposing the common E1 point. Its polynomial has degree at most twelve. A polynomial witnessing a given difference can be chosen before taking the point, so its vanishing costs at most $12/q^4$. All four basis arrays and eight digit planes participate in the implication to a polynomial identity. This never treats digit extraction as a polynomial.

For blocks 12 and 13 use the two witnesses in condition 4. Full difference span supplies a nonzero evaluation for every nonzero normal composed with packing P. In the even case use the two complementary physical coordinate sets and the maps P and $e_1P$ exactly as in [the restricted calculation](../jointcost/normals.md#blocks-12-and-13). Let $N(n,w)$ be the count there. Charge at most
$$
       \max\{N(128,2),N(64,2)+N(64,3)\}
$$
per block. The witnesses need not occur at one point, and the two blocks may use different witnesses for the same normal.

For block 14, S1 rows 66 and 77 contain the complete eleven slots of $T_0[12]$ and $T_0[268]$ respectively, both starting at column 4. These two images are independent uniform by condition 2 for that column. Fix the second image for this marginal calculation. Form the $176\times128$ matrix whose entries at row $(u,\ell)$ and column j are the differences of the two digits at address $2048u+16j+\ell$, $0\le u<11,\ 0\le\ell<16$. Each row is a Boolean evaluation of the raw difference polynomial, taking position $4+u$ and lane $\ell$.

Fix a target column. Its 176 distinct digits use 128 words in the first image. No other column uses these digits, although it may use other digits of a target word. As in [the dense E1 calculation](../earlierenergy/earlier.md#e1-and-the-suffix), enlarge these 128 words to the product grid with ten lower digits in $[-4,3]$ and one top digit in $[-2,2]$. Fix every other digit there. The other columns have span of codimension at least 49, while the target entries are independent with largest atom at most $1/5$. A dependence therefore costs at most
$$
             128(5\cdot8^{10}/q)^{128}5^{-49}
$$
by coordinate pivots and the union over targets. On full rank use P alone and pay $12N(128,2)/q^4$ for the fresh point. The point is sampled once for all three blocks.

Condition 2 implies every M row is active. For blocks 0 through 11 the [slot without a top plane](../pointcost/projected_slots.md) costs at most $1.72\cdot10^{-15}$ including selection. Each block from 15 through 29 has a whole T1 half from a certified live row, even if rows 60 through 64 vanish. Use [the affine half test](../shifts/argument.md), paying at most $(251/250)218\cdot2^{-289}$ jointly. These estimates give the [opening moments](../shortspan/openings.md#why-four-columns-work) at the prefix before the L2 proposal. Cap the binary part by 224 before using the independent opening point.

## Explicit tables with equal or opposite rows

Start with the [1,269-word table](../fullrankearly/README.md#a-root-with-an-explicit-identity-submatrix-up-to-row-operations). At each of the 23 indices $i=34+40k$, $0\le k<23$, independently keep row i or replace it by row $i-1$ or its negative. These are $3^{23}=94,143,178,827$ different fixed tables. Each replaced row and its predecessor has just one scalar unit and no E0 entry in column zero. Recombining a changed word gives $\pm128^d$, $0\le d<5$, in the centered range. It decomposes back to the specified digits.

After s replacements the two tail ranks and the two full ranks all equal $1024-s$. Indeed deleting the replaced rows and their old singleton columns leaves the same triangular minor. The discarded rows are signed copies. The deficit is at most 46. Two adjacent labels cannot both occur in a single column list of condition 2 because their consecutive 22 slots have distinct column numbers. Each list therefore stays independent. The smallest gain margin $32h-6r$ is at least 314, checked with **all** replacements by [the row count](independent.py). Restoring distinct singleton columns can only add independent labels.

On a passing mask the [original early minor](../fullrankearly/README.md#early-test) still works. The first 33 response rows precede the tail. In rows 33 through 59 each designated mask among indices 1 through 27 is unchanged and still occurs just once in the enlarged square. Extra scalar terms from the replaced rows are in lane zero. The sum there can have magnitude four and use a second digit. This does not change the measurement of the designated mask. With the zero ordinary query, the five E0 pivots are unchanged. For every ordinary query the test without E0 rows applies.

All these tables are even. For the two opening witnesses use the [positional odds](../middlecost/openings.md#blocks-12-and-13) $8^{2^j}$ and a Boolean lane choice in $\{4,5,6,7\}$. The only active entry on those lanes in each early row r comes from $c_r=43r+5$, with its six digit slots starting at $30+2r$. At lane $4+\ell$ the even entries read a shift of the stride-32 mask of root row zero by $4r+\ell$, times a common nonzero factor and $8^{30+2r}$. The mask is nonzero and is a unit on length 64 by the [short-pair criterion](../middlecost/openings.md#exact-input). In the 17 rows starting at 0 or 32, the first row repeats sixteen later with multiplier $8^{32}\ne1$. Thus differences recover the first vector and all the other vectors of that lane. The four lanes together cover all 64 shifts. The [placement checks](placements.py) verify their indices. The same witnesses work for all three choices at every replacement.
