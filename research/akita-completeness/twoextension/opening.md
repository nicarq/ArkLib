# Incidence and price of deficient tuples

Use exactly the [old test on a repeated row](../fiveactive/sources.md#the-root-test)
of lane rank at least two. Write $R$ for the raw L0 mask sum,
$q=2^{32}-99$, and $e_0=1,e_1,e_2,e_3$ for the
[extension basis](../excess/argument.md#experiment-and-notation).
The 16 affected physical columns are 96 through 111. The point and
Fourier comparisons are made before later stopping restrictions.
All probability bounds for R use its original, unconditional mass.

## Constant columns need no zero slot

Consider one of opening blocks 12 and 13. Its full affine matrix
has the [four kinds of difference rows](../excess/argument.md#charges-before-the-point).
If a column is zero there, the corresponding opening coordinate is a
constant C. In particular all the packed scalar entries at this
coordinate in the identity direction are equal to C.

For clarity the [second-level layout](../moving/history.hpp#L160)
stores 32 cell rows per S1 row b. The raw
[partial W](../moving/points.hpp) has four basis arrays of length
128. After width-256 digit expansion the cell for basis array t and
digit d is at
$$
     12288+32b+16\lfloor t/2\rfloor+2d+(t\bmod2).
$$
The [same linear packing P](../law/prefix.hpp#L32) acts separately
on each 128-cell. In block 12 use any b from 0 through 31, and in
block 13 any b from 32 through 59. In either block all 32 cells of
that b occur. Since each packed entry is in $[-16,16]$, C can be
taken in that interval. Recombine the eight digits and four arrays.
At this physical index i the equality implies
$$
  (P W_b)_i=C(1+16+\cdots+16^7)(e_0+e_1+e_2+e_3)
$$
at the fresh E1 point. At any Boolean specialization the position
and lane selectors in W read the actual base-field entries
$S_1[b,j]_{16k+h}$ at the same j and h for every k. A missing slot
reads zero. Therefore $P W_b$ has all coordinates in the base field.
For nonzero C the right side is outside it, since the radix sum is
nonzero modulo q and the four basis elements are independent. The
identity fails as a polynomial.

The degree-twelve common-point bound and a union over C and i give
exceptional mass at most $256\cdot33\cdot12/q^4$ before selection.
This fits in the same $2^{-39}$ allowance as the [earlier support,
noninvariance and determinant exceptions](../fiveactive/sources.md#openings-old-cells-and-total-loss).
On the retained law every constant column is zero. Its centered
digit contribution is negative, so omit it in the upper energy
comparison. All other singleton columns are active.

## From an affine deficiency to a sparse normal

Use the [short integer normals on four maps](../fewlanes/moments.md#what-reaches-the-first-two-digits)
only up to the Boolean specializations. On an ordered r-tuple of
physical positions, $1\le r\le4$, allow
$$
        \epsilon_r=12(2H_r+1)^r/q^4,\qquad
        (H_1,H_2,H_3,H_4)=(1,60,7200,864000).
$$
This is a per-tuple contribution. It covers all subtuple witnesses
used below by padding their coefficient vectors with zeros. Otherwise
a deficiency on any subset of distinct columns gives a primitive
integer normal satisfying all four identities at all Boolean points.

Now apply [the six-digit recombination](../fiveactive/opening.md#normals-surviving-every-polynomial-test)
at every retained lane of the old list. In those columns the odd
logical entries vanish. For each map the combination is constant
on the residues of the slot string. In the sum over each congruence
class of digit columns, the three even planes have identical sums,
and likewise for the three odd planes. Recomposition is zero modulo
19 since $19\mid 1+8^2+8^4$.

At least one physical parity of the primitive normal survives modulo
19. On the even parity keep the P and $e_2P$ identities. On the odd
parity use $e_1P$ and $(e_1+e_3)P$. In either case the opposite
parity contributes zero on the even logical space. These identities
give the [two rows w and w′](directions.md#the-two-axes-of-each-parity).
Transposing the negacyclic multiplication gives the coefficient rows
$wL,w'L$ on R with L the involuted span. Every projective direction
of test rank t therefore costs at most $\alpha^t$ on the good support
branch, $\alpha=.054$, by [the sign atom estimate](../fiveactive/sources.md#the-common-mask-sum).
The structural event for any tuple is the union of those tests on R.
It can be counted without knowing the eventual active set.

## The weighted counts

Each occurrence in the tuple has formal weight $p_i=w_i/224$ for
$w_i=1$ on multiples of four and 2 elsewhere. Thus the four axes
in [the direction table](directions.md#the-two-axes-of-each-parity)
are equiprobable. Given the axis each of its 32 coordinates has
weight at most $2/56=1/28$. These formal products count monomials.
They impose no independence assumption on the prover's inputs.

Write $N(k)=(19^{\max(k,0)}-1)/18$. With axis counts $a,b,c,d$
in the tuple the total possible number of parity-specific projective
normals is at most $N(a+b)+N(c+d)$. Repetitions can only reduce the
count. The formal mean is $J_r=(10^r-1)/9$.

Suppose at least one of the chosen ratios x is nonquadratic. The
[pure-direction bound](directions.md#consequences-across-the-two-factors)
allows all pure directions in one fixed parity and at most the
kernel count on the other. Name the first parity's counts a,b.
The weighted mean of $N(a)+N(b)+N(c-2)+N(d-2)$ is
$$
  P_r=\frac{(11/2)^r-1}{9}
      +\frac2{4^r}\sum_{j=0}^r\binom rj 3^{r-j}N(j-2).
$$

For a mixed direction on i and j axis positions within one parity,
take the axis with fewer occurrences first, resolving ties by the
fixed axis order. It has at most two positions. Its nonzero
coefficient survives in both factors. Fix its physical positions and
one projective coefficient choice, then normalize a representative.
For a fixed pair of field directions $[u:v]$ the other axis
coefficient is now uniquely determined in both factors, hence also
on the full even subalgebra. A zero coefficient cannot yield a mixed
direction. Otherwise the signed monomial basis makes the support
of that coefficient unique. Choose any one required nonzero
position. The remaining axis must include it, at formal weight
at most $\max(i,j)/28$. Crucially that position is determined
**before** counting the remaining axis positions. If it does occur,
there is at most one projective direction for the fixed first
coefficient and field directions, since we count normals on
distinct coordinates. This proves the upper mean per pair of
field directions
$$
   M(i,j)=N(\min(i,j))\max(i,j)/28 .
$$
It also covers an empty axis with value zero. Averaging
$M(a,b)+M(c,d)$ gives
$$
 L_r=\frac2{4^r}\sum_{s=0}^r\binom rs2^{r-s}
                         \sum_{j=0}^s\binom sj M(j,s-j).
$$

| r | $J_r$ | $P_r$ | $L_r$ |
|---:|---:|---:|---:|
| 2 | 11 | $13/4$ | $1/112$ |
| 3 | 111 | $589/32$ | $3/112$ |
| 4 | 1,111 | $1629/16$ | $51/448$ |

Charge every direction first at rank four. The
[direction proof](directions.md#consequences-across-the-two-factors)
then gives the following bounds for the weighted raw means of the
structural events on r positions.
$$
 \begin{aligned}
 b_r^{\rm large}&=J_r\alpha^4+(P_r+40L_r)(\alpha^3-\alpha^4),\\
 b_r^{\rm quadratic}&=J_r\alpha^4+4L_r(\alpha^2-\alpha^4).
 \end{aligned}
$$
The second case applies when both projected x are quadratic.
In every row the first bound is larger. Use $b_r$ for the applicable
bound, or for the larger one unconditionally. If another input
argument gives $\dim_F(wL+w'L)\ge t$ for every normal, use
$J_r\alpha^t$ instead. Here the full span uses every listed lane. This includes the [odd-rank improvement](../fewlanes/pricing.md#the-previous-rank-test-also-improves).
[incidence_two.py](incidence_two.py) checks these counts by the
binomial formulas and a second enumeration of all $4^r$ axis labels.

## The extra moment costs

Use the [one-relation Fourier estimate](../fewlanes/moments.md#one-dimensional-relations-in-the-fresh-opening)
on the active coordinates, with the independent reference restricted
to the same subset. We have bounded the structural events for all
deficiencies of the distinct columns. These bounds cover in
particular the expensive tuples with no singleton outside the span
of the others.

If the full affine rank is at most $r-2$ and all r positions are
distinct, the first $r-1$ are deficient. If a pair repeats, deleting
one of those two occurrences preserves the entire distinct set.
For a given equality the weight of the longer tuple is at most
$1/112$ times that of the shortened tuple. This bounds the
reduced-rank incidences and the designated equal-pair incidence by
$$
 f_3=(1+3/112)b_2,\qquad f_4=(1+6/112)b_3,\qquad e=b_3/112.
$$
For the equal-pair term we count only deficiencies on the distinct
set, as required by the moment argument. All smaller tests used on
a tuple were included in its original point allowance.

The resulting normalized additions to the second, third and fourth
moments are
$$
 A_2=381 b_2+.001,\quad A_3=5220 b_3+8780 f_3+.02,\quad
 A_4=72000 b_4+73000 f_4+188000(b_2+e)+1 .
$$
The first-order addition vanishes apart from the separate Fourier
allowance. The structural tests depend only on the prospective
L0 masks. Use [the disintegrated rates](../fewlanes/pricing.md#keeping-the-raw-mask-mass)
with those raw means, paying the point and Fourier exceptions at the
same deterministic maxima. In particular no conditioning on a
successful projection or on the realized active set is required.
