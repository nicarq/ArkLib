# Opening moments from local projections

Use [the source test](sources.md) and the [column coordinates](../excess/argument.md#charges-before-the-point).
In blocks 12 and 13 drop the constant-zero columns from the centered
sum $O=\sum_i w_i g_i$, $g_i=d_i^2-43/2$. Let $O_*$ be the analogous
sum on independent uniform field coordinates for the remaining set,
independent of the masks given this prefix. The complete digit grid
has scalar moments $0,378.25,5151,331263.0625$. Replacing the grid by
the field changes the r-th moment by at most $2(99/q)42.5^r$ since
$q=2^{32}-99$. Convolving the absolute upper moments including all
weights bounds the first four moments of $O_*$ by
$.001,N,2N\cdot397,3N^2$, $N=157353$, with absolute values on odd
powers. The expansion has nonnegative terms after taking absolute
values, so the same numbers hold for every subset. The arithmetic is
in [replay.py](replay.py).

For an ordered tuple of r physical positions, $1\le r\le4$, count
the difference between the conditional expectation of its product
of g's and the independent-coordinate expectation. For even powers
take the positive part and for odd powers the absolute value. The
same position in a tuple always reads the same variable.

## What reaches the first two digits

Write the four maps as $e_tP$, $t=0,1,2,3$, for the packing P and
the [opening basis](../excess/argument.md#experiment-and-notation).
Use the early differences from [the short normal proof](../fiveactive/opening.md#a-test-on-one-tuple)
with **all four** maps. Each uses at most four input digits, so all
difference entries have magnitude at most 60 and the same minor and
cofactor bounds apply. More explicitly, on the s distinct columns take
a maximal nonsingular minor of the stacked differences and solve for
each remaining column in its span. The pivot coefficients from
Cramer's rule and the determinant on the additional column give a
basis of integer relations over the rationals, with individual entries
bounded by $H_r=(1,60,7200,864000)_r$. All minors through size four
have magnitude below q and so column ranks, also after removing any
column, agree with the ranks modulo q. The stacked rows are among
linear combinations of the full affine differences.

For every such bounded relation, recombine the eight digits and four
basis arrays. The [raw E1 partial](../moving/points.hpp) is a
degree-twelve polynomial at one common point over $\mathbb F_{q^4}$.
As in the earlier proof, a relation that fails as a polynomial costs
at most $12/q^4$ before selection. The union for this tuple costs
$$
            \epsilon_r=12(2H_r+1)^r/q^4 .
$$
All normal candidates are allowed in this count, including those
picked after seeing the point. Otherwise at all Boolean evaluations
the relations hold as integers, since $4H_4\cdot4\cdot8<q$. For
each fixed lane the chosen rows visit all m rotations. Each of the
four mapped combinations is constant on the slots of a given residue
modulo g. Evaluating on the two zero slots at k from the source test
therefore forces zero on digits 0 and 1 at j. This is a statement
about linear recomposition followed by evaluation. No polynomial
degree is assigned to digit extraction.

Thus the matrix formed by the four maps on those two digits has
rational rank at most that of the full affine matrix restricted to
the tuple. Any distinct column in the span of the others in the latter
is also in the span of the others here. Indeed the span condition
passes to the stacked differences, then to a rational relation with
a nonzero coefficient on that column, and every rational relation
is a combination of the basis just transferred.

## Counting the incidence

Write each physical index as $16j+a$, $0\le j<8$, $0\le a<16$.
Here j is the orientation within a group and is unrelated to the
source column in the preceding argument. Give each ordered position
weight $w_i/224$. Equivalently j is uniform and a has probability
$w_a/28$, with weight one on multiples of four and two elsewhere.
These formal weights count monomials.

Within group a the eight logical entries are the four adjacent pairs
of the [source table](sources.md#a-local-test-on-the-digits) at
$2a,2a+1,32+2a,33+2a$. For a single digit write them as
$A,B,C,D,E,F,G,H$. Their packed vector is
$$
            (A,B+H,C+G,D+F,E,F-D,G-C,H-B).
$$
Apply the identity and the sums of forward and backward negacyclic
shifts by one, two and three to get the four output rows.
Let $M_j$ take the independent input slots within this group to
orientation j of those four rows. Here independent refers to formal
variables after identifying equal slots and removing zeros. The
distribution enters only through the projection comparison.

The following reductions are over the rationals.

* In the even or odd case the two orientation parities occupy
  complementary coordinate planes of the four output rows. A
  relation can be restricted to either parity separately.
* In the twin case with **all** orientations even, orientations 0,4
  have image in the plane spanned by $(1,2,0,0),(0,0,2,2)$. The
  images for 2,6 are in the plane spanned by $(0,1,1,1),(1,1,0,-1)$.
  These planes are complementary. Use the same restriction by type.
* Otherwise retain all orientations together.

Ignore tuples with just one distinct position, since active singleton
columns are nonzero. For other tuples the expensive case is deficiency
of the distinct columns and absence of a singleton occurrence outside
the span of the others. We call this event B. A singleton occurrence
is a position used exactly once. Every group and type containing
such a position has a rational relation with at least one nonzero
coefficient in that group and type. If there is no singleton, the
only remaining possibility through degree four is two different
positions repeated twice each. Deficiency of the two active columns
makes either one a valid target.

Choose a target group and type with l distinct orientations, and let
c be the number of other distinct columns of that type. If we also
require full affine rank at most b, the span of those other mapped
columns has dimension at most $d=\min(c,b)$. Clear denominators in
the coefficients on the target group and divide **just those
coefficients** by their gcd. The resulting nonzero combination of
target columns lies in the rational span of the other columns, which
are fixed from other groups. Reduce the target coefficients modulo
11 to a projective point $\lambda$. This gives a necessary condition
even when gcd division has introduced denominators elsewhere. Indeed
the integer vectors in the other rational span reduce to a space of
dimension at most d, since all its larger minors vanish over the
integers. This reduced space depends only on those other columns.

For each $\lambda$ compute $n=\operatorname{rank}_{11}
(\sum \lambda_j M_j)$. Fix all input coordinates except n pivot
words of the target group. On the two digits the map of the $2n$
remaining variables is injective modulo 11. The condition of
membership in the fixed space has an affine preimage of dimension
at most d. Project it injectively onto at most d coordinates.
In the free-parity comparison each digit has eight possible values
distinct modulo 11. In the fixed-parity comparison each low digit
has four and each next digit has eight. The respective fractions of
the possible pivot assignments are at most
$$
         \frac{8^d}{64^n},\qquad
         \frac{8^{\min(n,d)}4^{\max(0,d-n)}}{32^n}.
$$
We count on the comparison grid, so there is no conditioning on
other words of the actual product. Sum over projective points, cap
at one, and take the minimum over eligible targets. Apply the
[projection bound](projection.md#the-comparison) once to this union
with dimension four times the number of groups, or eight times for
the both case. The density multiplies the fraction. Add $10^{-17}$
only once per tuple.

[incidence.py](incidence.py) enumerates the equality partitions of
the a indices and all $8^r$ choices of the orientations. The numerator
weight for a partition with group sizes $s_1,\ldots,s_k$ is
$\sum_{a_i\ \mathrm{distinct}}\prod w_{a_i}^{s_i}$. Its recurrence
takes the free first sum $4+12\cdot2^{s_1}$ times the remaining
distinct sum and subtracts mergers with each of those remaining
groups. The total equals $224^r$. Write $b_2,b_3,b_4$ for the resulting
weighted bounds on B with rank at most $r-1$, and $f_3,f_4$ for
the bounds with rank at most $r-2$ for the last two powers.
Write e for the latter fourth-order incidence restricted to tuples
with first two positions equal. These are upper bounds on structural
tests depending only on R after the point exception is charged.
They also upper-bound the incidence restricted to any active subset.

## One-dimensional relations in the fresh opening

Use [the shared-point Fourier estimate](../excess/argument.md#the-shared-point)
on the complete affine difference matrix. A frequency outside its
kernel has character expectation at most $9/q^4$ in absolute value.
On the kernel the character is constant. Thus comparison to the
uniform affine span costs at most $9\cdot1200^r/q^4$ per monomial
even when the columns are dependent.

A singleton outside the span of the other columns forces its
frequency to be zero on the kernel. On the affine span it contributes
the mean of one independent uniform field digit. Its magnitude is
below $2\cdot10^{-6}$. Therefore the error against the independent
reference, before the small Fourier error, is at most
$4\cdot10^{-6}42.5^{r-1}$ for such a tuple. For a full-rank set
of distinct columns the comparison is exact on the affine span.

For B at rank exactly $r-1$ and $r\ge3$, all r positions are distinct.
A single repeated position would imply full rank on the distinct set
or rank at most $r-2$. The one-dimensional frequency kernel has a
generator with every coefficient nonzero, since none is a singleton
outside the span. Its zero frequency gives the reference value.
The remaining terms have magnitude at most
$$
   \sum_{x\ne0}|\widehat g(x)|^r
      \le379\,(379/2)^{(r-2)/2}.
$$
The first step uses Hölder on the frequency line. The second uses
Parseval and equality of magnitudes at opposite frequencies on the
odd-order field. The two prices are below 5,220 and 72,000.

On B in degree two, Cauchy on the uniform affine span with good
singletons costs at most 381 including the reference. In degree three
at rank at most one, Hölder gives $331500^{3/4}$ and the reference
contributes at most $.001\cdot379$. Use 14,000. In degree four at rank
at most two, use
$$
 g_i g_j g_k g_l\le(g_i^2g_j^2+g_k^2g_l^2)/2 .
$$
An independent pair costs at most $379^2$, otherwise use 331,500.
A negative independent-reference fourth monomial has magnitude below
six because it contains a singleton. A distinct failed pair costs
incidence at most $b_2$ and an equal pair on this event at most e.
The point exception is accounted for on the whole four-tuple, whose
relation space also transfers its pair relations.

The normalized additive errors, after the separate point and Fourier
fees, are therefore bounded in raw mean by
$$
 A_1=0,\quad A_2=381 b_2+.001,\quad
 A_3=5220 b_3+8780 f_3+.02,\quad
 A_4=72000 b_4+73000 f_4+188000(b_2+e)+1.
$$
The decimal allowances cover the singleton-mean errors. The actual
moment additions use $224^r A_r$, with the mask-dependent indicators
kept until the [price integration](pricing.md).
