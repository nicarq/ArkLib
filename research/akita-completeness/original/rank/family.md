# Eleven entire donor blocks on an explicit fixed-root family

This is a concrete application of donor.md and root.md. For the family below the joint grid comparison of donor.md holds for S₂ rows 16–21 and 24–28, or any subset, at total exceptional cost <2^-151 and density cost at most (2^32/q)^(110·2048). There is no remaining early rank test on this family. The conclusion is about the actual donor law before the L2 search. It does not itself price L2 passage, T₂ tile rank or L3 exhaustion. Run family.py together with the earlier checks.

## Inputs

Use the ordinary zero query and the 1071 assigned terminal columns of root.md, taking the special block b*=0 and the unit-column order there. Additionally, in block 0, put a single constant unit at each big column k=43t+4 for t=4,…,34. Take all other entries zero. Any of these 31 earlier units may independently be negated. The 47 special terminal columns can be assigned their stated exponents in any order. All assignments are made before setup and masks. These matrices are genuine native digits, encoded coefficientwise as sums of the corresponding signed powers 128^a. Each column has a single active block, so every root proposal passes and each root response cell is a signed shifted expanded mask. Its entries lie in [−2,2], occupying only the lowest radix-8 plane. In particular the first query gives e₀=0 and the only nonzero fixed rows of S₁ are among rows 4–59, all supported at even big columns. The root conditions and the auxiliary B₀ comparison are those proved in root.md.

## Windows replacing those in donor.md

Use t=76 and take the following sets of big slots. All intervals are half open.

* Take all even indices in [32,126) ∪ [220,252).
* Let Q consist of 2u+1 for u=66,…,108 except u=76. Its size is 42. Let P consist of the odd indices in [41,80) together with 93. Its size is 21.
* Form R from the even indices and P and Q. It has size 126. Reserve the ten big slots 33,35,37,39,81,83,85,87,89,91, i.e. all their 80 degree-256 slots J. Their B₁ inputs touch no T₁ row below 4 or in 60–64.
* Let L be [32,252) with R, the ten reserved slots and 152,153 removed. It has size 82.

We will prove that the fixed rows span every requested coordinate on R, and D₁ can be cleared independently on Q. For row 65 in donor.md use Q in place of R₁. For row 109 use P in place of R₀. Their sign and full projection ranks before any variable T₁ products are imposed are at least 1024 times the cardinality minus 511 and 2048 times the cardinality minus 511. This follows just by using the odd coordinates where the fixed rows vanish. Both tests meet the bounds of donor.md. Because the odd slots of Q now use variable openings, when adding a T₁ product at u with 2u+1 in Q, temporarily hold that single slot fixed. The even slot 2u is absent from R. Hence D₁ restricted to these directions uses no opening digits of row u. No cross-row dependence enters the selected pivots since every group they touch is internal to u. Test the new product on this smaller space, then release the temporary slot. Even allowing 43 preceding variable products, the one-sign dimension lower bound becomes (126−1−56−43)·1024−511, enough for the original estimate. There is no need for the D₁ rank to remain full after the temporary restriction.

For the last t=76 formal-product estimate, neither L nor R sees its opening multiplier. Directions on L are corrected in R as before. For each fixed pivot index in a big cell, the number of top hits in L is checked by family.py. The labels of the affected eleven-plane groups stay internal to row 76. With 8/3 bits per lower pivot and two per top, the margin is still ≥200 bits per Hankel rank. All other steps of donor.md apply with the stated windows. The selected fixed T₁ indices for the eleven blocks lie within 4–59.

## Independence of the fixed rows

Big columns k in the native root give the occupied positions 6k in the fixed responses, split into width-256 rows. The 31 early entries give distinct pivots within each column-residue class. In row 34 there are also terminal monomials beginning at local 230, so that its early pivot remains clear. Row 35 is filled at its residue positions by the remaining special monomials and has a nonzero entry outside the earlier pivot positions. The masks in these rows depend only on root block 0. Nonzero short polynomials have nonzero projection onto either CRT field.

Rows 36–59 come from the terminal unit columns. The active positions in R of these rows use distinct independent unconditioned root masks, none from block 0. The three residue classes of row indices modulo three see disjoint columns, since 256u+c must be a multiple of six. Their numbers of available columns are 20,21,22 for 18,19,19 rows respectively. Add rows in order within each class after the earlier pivots. At every step there are at least three positions beyond the dimension of the preceding span. Each projected mask has largest atom 2^-128. Indeed the root rank prefix has 2^87 distinct signed-support-free choices, as checked from the binomial counts, and has a further 41 sign bits. Projection to one degree-1024 CRT factor is injective on these short masks by the paired-square argument. Conditioning on a set of coordinates determining the preceding span leaves at least three independent masks to match. A union bound over 24 rows and two signs costs ≤48·2^-384.

## D₁ on the odd setup slots

The coefficient ring used for point coordinates is the degree-four field over F in Stock.basis. To see this concretely, take ζ of order 16 in an algebraic closure and use the basis 1, ζ^i+ζ^(−i) for i=1,2,3. The multiplication rule is Stock.basis. The orbit of ζ+ζ^(-1) has length four since q^2 is 9 modulo 16 and q has order four there. The three nonconstant basis elements are monic polynomials of degrees 1,2,3 in the first, so this gives the claimed field. Thus each fresh L1 point coordinate is uniform on q^4 elements.

Write E[u,a,i] for component a and coefficient i of the L1 opening at block u, 0≤i<128. Slot 2u+1 supplies the eight unpacked digit planes of the last two extension components, in 256-coefficient polynomials. Their linear combinations include

    P_u(X) = Σ_i (E[u,2,i] + X^128 E[u,3,i]) X^i .

View these as homogeneous binary forms of degree 255 by padding. If the 42 forms for 2u+1 in Q have no common projective root, the formal D₁ increments on these slots span all 511 coefficients. Indeed over the algebraic closure choose one nonzero form, then a linear combination avoiding each of its finitely many roots. Two such coprime degree-255 forms multiplied by arbitrary degree-255 forms span degree 510, because the two 256-dimensional spaces intersect in exactly the line of their product. Full rank descends to F. No factorization over F is required.

### Point weights

The weights in Stock.openingEarly are products over twelve independent point coordinates, four for h∈[0,16) and eight for j∈[0,256). Discard points where at least two coordinates equal zero or one, or where fewer than three of the six coordinates for h and the bottom two bits of j have field degree four. The total cost is at most

    (4 binom(12,2) + binom(6,4))/q^8 < 2^-246,

since non-generating elements lie in the degree-two subfield. Among those six axes choose three of degree four. The eight products over those three axes span the extension over F. Indeed factor out the nonzero product of the three 1−p terms. Adjoining a factor p/(1−p) to a proper nonzero span increases its dimension since invariance would imply invariance under the entire field. Start from the span of one and apply this argument three times.

For any nonzero F-linear functional of the weight, even with values in an extension field, at least 240 pairs (j,h) with 4≤j<252 give nonzero evaluations. To count them keep the other nine axes fixed and use the preceding three-axis cubes. The eligible j form whole blocks of four, so the cubes stay inside the interval. There are 248·16/8 cubes. At most 256 cubes can be killed by the one possible degenerate outside axis, leaving at least 240. A nonzero outside factor simply rescales a spanning set. This argument also covers an axis selecting unequal numbers of eligible j on its two sides.

### A scalar atom bound

For a fixed projective value θ, the condition P_u(θ)=0 is a linear equation in raw S₁ digits. At zero the relevant functional is component 2 and i=0. At infinity use component 3 and i=127. Otherwise the functional for i is θ^i times component 2 plus θ^(128+i) times component 3. All are nonzero as maps of field weights into the algebraic closure. The 240 pairs for one i use at least 120 independent T₀ field words on the grid. Indeed the input index is 2048j+16i+h within this row, and the same word would require matching offset modulo 256 and membership in the same eleven-plane group. For fixed i there are at most two j in such a group with the same offset and h. At a finite nonzero θ the 128 indices i together give at least floor(240·128/11)=2792 independent words, since one word supplies only eleven digits. All chosen groups are strictly inside the row. Other groups may be held fixed.

The contribution of any selected raw word to this linear equation has maximum atom ≤1/4. A nonzero top coefficient gives this by fixing the lows. Otherwise a nonzero lower coefficient even gives ≤1/8. In the latter case one may sum over the top without constraint. This argument works with extension-valued contributions, which lie in a finite vector space over F.

For N even, a sum of N independent such contributions has maximum atom at most binom(N,N/2)·2^(-N), for N<q. For completeness let φ be the characteristic function of any one contribution on the dual of its finite additive group. The probability that two independent copies agree is ≤1/4. For a character χ, condition the difference Δ on being nonzero. Then

    |φ(χ)|² ≤ E[(1 + Re χ(Δ))/2 | Δ≠0].

Indeed the exact expression is 1 minus the probability of a nonzero difference times the conditional mean of 1−Re χ(Δ). Apply Jensen to the N/2 power and average over χ. At any nonzero difference the character values are uniform on the q-th roots, so the average of ((1+cos θ)/2)^(N/2) is the stated binomial ratio by expansion. Fourier inversion and Hölder for the N contributions give the bound. Additional independent contributions can be fixed.

### Common-root bound

Hold the boundary word groups fixed across rows. Use the preceding estimate with N=120 at zero and infinity, independently on all 42 rows. For a finite nonzero common root, use the first three rows as a seed. A seed polynomial vanishing identically forces at least 16 independent coefficient equations, using component 2 at i=0,…,15. These use disjoint words since 16i+h are disjoint modulo 256 for these i. Thus if A_N=binom(N,N/2)/2^N, the probability of three identically zero seeds is at most A_120^48. Otherwise there are at most 255 candidate roots from a nonzero seed, each tested on 39 other rows at N=2792. Boundary groups were already fixed and the selected interiors are independent. The total common-root price is at most

    2 A_120^42 + A_120^48 + 255 A_2792^39 < 2^-157.

This uses the full T₀ digit grid under the auxiliary B₀ comparison in donor.md. The factor less than two returning to the actual grid is included in family.py, along with the fixed-row exceptions and the earlier 2^-152 budget. The total is below 2^-151. No additional price for an L1 proposal is incurred in the fixed-row or D₁ argument, since those maps precede selection and involve no L1 mask.
