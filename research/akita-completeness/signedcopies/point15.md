# Block 15 on signed repetitions

Use the same fixed ideal experiment, notation, setup addresses and
one-proposal comparisons as [the preceding result](body.md). For the first
five rows of $S_1$ let f and t be the sums over the two big CRT fields
of the rank increases over $V$ of rows 0–3 and 0–4 respectively.
These ranks depend on the L0 masks but not on setup.

**Result.** For every nonzero signed repetition as above, all ten images
of block 15 admit a joint comparison with selected exceptional mass
below $4\cdot10^{-12}$. There is no tail, sign pattern or column
activity assumption. The branch with $t>0$ alone costs less than
$2^{-47}$ before the transfer. The other branch uses the opening
point and the repeated-image geometry.

## A restricted paired estimate

Use the [block 15 exposure](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block)
of x, the necessary early T1 values, A0 high, the ordinary products B0 and
D0, and the binary chains. For a given active physical row restrict to a
chosen strip of whole big entries. Its pullback belongs to the restricted
observation span. Only for the list bound, defer the actual values of the
early T1 measurements. Their multipliers are fixed by the coins. No
reaching indicators beyond the ones used for the local source are
required there.

Here is a variant of [the ordinary half-rank argument](../response/response.md#half-dimension-for-ordinary-products).
Write g for the observation map on that strip, of scalar rank at most D.
Let $\ell$ insert free coefficients at the first 64 places of each
128-entry cell and r insert them at the last 64 places instead. Write
$L=g\ell$ and $R=gr$. For a paired functional with sign $\iota^2=-1$
the pullback vanishes on $r-\iota\ell$.

For whole reduced big products, ordinary products at widths at least
128 and ordinary high parts we have $L=TR$. On a reduced product T is
multiplication by $X^{-64}$. On an ordinary product or its high part T
takes the coefficient 64 places above each index, with zero fill. Indeed
the input shift does not wrap within any product slice and gives the
ordinary forward shift of the product. Modulo x, A0 uses the high part
of an ordinary response product. Subtract its x term when defining g.
On these blocks $I-\iota T$ is invertible by nilpotence or because
$X^{64}=\iota$ would imply $X^{2048}=1$.

We may include one observation of the first half of a reduced big
product, by using the zero-filled T there too. Then $L=TR+E$ with
$\operatorname{rank}E\le64$, since only the last 64 readout places are
missing their successors. Put $e_0=64$ in this case and zero otherwise.
For $J=R-\iota L$,
$$
 L=(I-\iota T)^{-1}(TJ+E),\qquad
 \operatorname{rank}g=\operatorname{rank}[J,L]\le2\operatorname{rank}J+e_0.
$$
A paired pullback is in the kernel of restriction to $r-\iota\ell$
on the dual image of g. The restriction has rank $\operatorname{rank}J$.
Thus the list from [the first calculation](body.md#lists-and-signed-digits),
including the projective count of nonzero functionals, has size at most
$$
 P(D,e_0)=\frac{q^{128}16^D+
             2q^{64}256^{\lfloor(D+e_0)/2\rfloor}}{q-1}.
$$

On a strip meeting h spatial groups $11j+[0,11)$, all eight ordinary
B0 products together cost at most $(h+1)511$ scalar dimensions. Indeed
one can use a common product with the negative digits and h products
with the differences of positive and negative digits, as for the
reductions in [blocks 8 and 9](body.md#smaller-ranks-and-both-later-blocks).
This count needs no assumption on the signs.

## When an early product adds rank

Use the [actual readout](../fifteen/argument.md#the-two-raw-readouts).
Offsets 28–63 recover the four full T1 products 0–3 and the first half
of product 4. Its rank conditional on x is at least $1024 e$, where
$e=f+\lceil(t-f)/2\rceil$. The four whole products have rank $1024 f$.
On their kernel, either remaining big CRT component alone is visible
in the endpoint half when the other component is fixed.

If $e\ge2$, restrict to those 36 entries. They meet at most five spatial
groups. Use all five whole products for the full fibers. On the strip
the observation rank is at most
$$
 D=2048+2047+7\cdot511+255+1024t.
$$
This includes x, A0, six possible B0 maps, D0 and the only binary product
that can meet the strip. That last product has at most four big entries
of bits on these offsets, so enumerate all $2^{8192}$ multipliers.
The remaining maps are known given x and the coins. This list is fixed
before conditioning on the T1 values. Its per-row exceptional mass is
at most $2^{8192}P(D,0)q^{-1024e}<2^{-9000}$, by the stated readout
rank and uniform affine fibers.

If $e=1$ and $t=1$, take any moving product among the first five.
Use one half of it within offsets 32–63 and observe all five whole
products. Such a half has rank 1,024 conditional on x because the
moving component alone has that rank. If $e=1$ and $t=2$, then
$f=0$. Now take offsets 60–63 and observe only the first half of
product 4 along with x. No other part of this product occurs in the
block, and the earlier four products are fixed given x. The extra
measurement has scalar rank 1,024.

Either four-entry strip avoids both binary chains and meets at most
two spatial groups. In the two cases respectively $e_0=0$ or 64. Thus
$$
 D=2048+2047+4\cdot511+1024=7163,
 \qquad 10P(7163,64) q^{-1024}<2^{-47}.
$$
For the actual comparison impose the measurements stated for the chosen
case and the ordinary and binary observations that fix $S_1$. The
joint target rank then suffices by uniformity on affine fibers. The
branches here depend only on the masks, so use the larger of the two
conditional bounds.

## When t vanishes

Write $m=\sum_i s_i m_i$ for the aggregate stride-32 L0 mask. Except on
mass $2^{-128}$ it is nonzero by fixing every mask but one. When nonzero
it is a unit. The absolute integer coefficient bound is 2,048 and the
ordinary short-pair inequality applies. A response at any active column
j is $m V_j$, a unit. Use the
[integer response convention](../coincident/activation.md#one-proposed-l0-draw)
on a passing draw.

If $t=0$, each early row is either zero or $CV$ with C a unit in both
components. Indeed a nonzero short slot is a unit there. Such a row has
exactly the support of V. Suppose a fixed active column j below 213 has
its six response slots wholly within one row, starting at local offset k.
That row is nonzero. Then
$$
 m V_j=C\sum_{h=0}^{5} 8^h V_{k+h}.
$$
The sum on the right must be a unit. Choosing any fixed active index l
of V, its short row entry $CV_l$ is therefore m times a fixed unit.
If l is outside the row the case is already impossible. The linear
map from the 64 aggregate coefficients to that short entry is injective
over F. Pivoting on 64 scalar coordinates gives at most $8^{64}$
possibilities for m.

Here is the mask atom estimate. In the [unfiltered stream](../refs/stream.rs#L10)
the 31 unit sites cycle through all $\binom{64}{31}$ choices as the
$2^{87}$ support ranks increase. Each specified site is a unit site
with probability at least
$(1-\binom{64}{31}2^{-87})31/64>12/25$.
Except for the binomial lower tail on the 64 coordinates, each of
them receives at least 256 independent signs of magnitude one among
the 1,024 masks. Freeze the supports and all but 256 such signs per
coordinate. The remaining independent sums have maximum atom
$2^{-256}\binom{256}{128}$ each. Thus the mass of $t=0$ with an
active whole label is at most
$$
 2^{-128}+64\Pr[\operatorname{Bin}(1024,12/25)<256]+
       \left(8\binom{256}{128}2^{-256}\right)^{64}<2^{-83}.
$$
Only one whole label was chosen in advance.

If the active columns below 213 have no whole label there must be an
active split column among 42, 85 and 170. When no whole label is active
all first-five-row support lies in $[0,4)$ or $[252,256)$, including
the possible column 213. This cannot match the support of V. A nonzero
m makes at least one of the split-label rows nonzero. The same support
argument shows that if all columns below 213 vanish, $t=0$ forces the
first five rows to vanish, since only column 213 could contribute and
its early slots are at 254–255.

## Preparing the remaining case

We may now suppose $V$ is supported on columns 213 and above and all
first five early rows vanish. We first show that the B0 reductions
can be held for a list count independently of x outside a small
exceptional set. Only row zero of the third setup matrix needs this
argument, because its projection sees the adaptive first binary product.

### Reduction law

Write $D^+,D^-$ for the tuples of 88 width-256 digit planes of x and
its negative. At spatial group j and a local tap, band v uses the
corresponding plane of $D^{s_{128v+j}}$. Let $A_j^+,A_j^-\in F^8$
be the indicators of the two signs across the eight bands. For any
x the eight reductions are in the image generated by all $A_j^\pm$
with arbitrary $R_{256}$ coefficients. We prove that outside mass
$2^{-3800}$ over x, their law conditional on x is uniform on this
same fixed image.

For this proof the lower ten radix-eight planes on each of the 2,048
words may be dominated by the full independent digit grid with factor
$(2^{32}/q)^{2048}<2$, since at most four values have any given ten
digits. Process each native group in increasing digit order so the
incoming carries are known. Projections to either factor of $R_{256}$
are injective on a single short plane by the small-pair inequality.

On the group $j=0$ the V columns vanish. In either field the two vectors
$D^+,D^-$ are independent except on the following events. A relation
with equal nonzero coefficients would force all lower carries zero,
since the sum of the two projected planes can vanish only when the
whole short sum vanishes. This costs at most $2(7/8)^{80\cdot256}$.
For unequal coefficients, normalize their difference to one. In each
lower plane, the 256 outgoing carry bits then determine the entire
projected positive plane and hence its 256 digits. Over the 80 lower
planes the cost in either field is at most $2q^{128}2^{-80\cdot512}$
by taking the one free field coefficient. Union over both fields.

A scalar dual relation on the B reductions on the kernel of x pulls
back to the x span. On group zero its pullback is zero. Independence
there forces the sums of the band duals against both indicator vectors
to vanish, by transposing the two-product surjection. In particular
the sum of all band duals is zero. On group j the remaining coefficient
then acts on $D^+-D^-$ by a single reduced-product functional $w_j$.
If some $w_j$ is nonzero the scalar rank of the associated multiplication
pullback on each plane is $r=128$ or 256. There are at most $2q^r$
choices with this rank by the two field factors.

Fix j and this nonzero coefficient, and restrict to the 80 lower
planes. The eighty resulting pullbacks must be in a fixed space of
dimension at most 2,048, the projection of the x dual span. The
linear map from the eighty difference planes to these pullbacks has
rank $80r$. Thus there are at least $80r-2048$ scalar equations on
the differences. Apply elimination with pivots in the **last**
participating plane first. This leaves, at each plane in forward
order given the previous planes, the indicated number of independent
pivot constraints in that plane. For each fixed incoming carry the
digit difference is $2d^+-c_{\rm prev}+8c$ and has at most two
preimages among eight choices of $d^+$. Each pivot therefore costs a
factor at most $1/4$. The total additional exception is bounded by
$$
 128\sum_{r\in\{128,256\}}4q^r\,4^{-(80r-2048)}.
$$
The fixed dimension here is for the map to x, independent of the
value of x. It is not a conditioning on the digit arrays.

On the complement every $w_j$ is zero, so the dual already annihilates
the asserted fixed image. This proves surjectivity on the kernel of x.
All attainable affine translates are the same image because the
unrestricted reductions lie in it too. This justifies using the fixed
uniform law of the reductions in the following count. No A0 or D0
value has yet been retained.

## Five opening rows

For a physical output a, choose the following sets. Slot indices refer to
the eleven big slots of the common positive digit array. The set I has
six consecutive slots starting at i, and J is its complement. Select
the five indicated rows R of $S_1$. The last two columns are witnesses
for a determinant calculation below.

| a | i | R | Two powers | Matching in J |
|---|---|---|---|---|
| 0 | 5 | 99,100,104,105,106 | 16,32 | 1,3,4,2,0 |
| 1 | 5 | 100,101,105,106,107 | 2,8 | 1,4,2,3,0 |
| 2 | 0 | 98,99,100,104,105 | 1,16 | 9,7,10,6,8 |
| 3 | 0 | 99,100,101,105,106 | 16,64 | 10,8,7,6,9 |
| 4 | 0 | 100,101,102,106,107 | 1,8 | 8,10,6,7,9 |
| 5 | 5 | 98,99,100,104,105 | 1,8 | 2,4,0,1,3 |
| 6 | 5 | 99,100,101,105,106 | 1,8 | 4,0,2,1,3 |
| 7 | 5 | 100,101,102,106,107 | 1,16 | 4,2,0,1,3 |
| 8 | 0 | 99,100,104,105,106 | 1,16 | 8,10,6,9,7 |
| 9 | 0 | 100,101,105,106,107 | 1,16 | 10,7,8,6,9 |

### An observation space fixed by six slots

For each $r\in R$ restrict a failed joint dual identity to the two setup
entries at $64a+2(r-96)+\{0,1\}$. These encode the complete $E_1[r]$
in the source. The resulting ten addresses have residues modulo eleven
in I, meet only two spatial groups and are disjoint from group three.
This uses the [physical placement](../fifteen/argument.md#the-two-raw-readouts).
For an address $11h+u$ on the restriction add the opposite variation at
$33+u$. That correction has zero target contribution since offsets
33–43 use zero early products. It also misses both binary chains.
The corrected ordinary B0 products use only differences of positive and
negative digit arrays on I, once per spatial group. Indeed in band v the
multiplier difference is
$$
   (1_{s_{128v+h}=1}-1_{s_{128v+3}=1})(D^+-D^-)_{u},
$$
where the subscript takes the eight consecutive planes of the big slot.

For $a>0$ the dimension of the remaining observations on the corrected
variations is at most
$$
             D=2048+2047+2\cdot511+511=5628.
$$
These are x, A0 high, the two possible B0 ordinary changes and D0.
For $a=0$ the original and correcting addresses lie below 213, so x
and A0 have zero change. The only added cost there is 255 for the first
binary product on B0 bits. All corrections are scalar linear combinations
of whole big entries so they commute with the input shifts in
[the paired estimate](#a-restricted-paired-estimate). In all cases
use $D=5628$ and $e_0=0$.

The restricted observation **maps** are fixed by the coins, both signs
of the digits on I and, for row zero, the B0 reductions. On the good x
set use the same uniform reduction measure for every x as just proved.
The existence of the rank-failure identity is necessary on the full
affine leaf. The list is constructed on this smaller information before
conditioning on that leaf.

Use the [bilinear grid count](../foldlaw/argument.md#counting-a-bilinear-image-on-a-grid)
to include all possible nonzero functionals. Inverting the multiplier
and undoing packing are bilinear in the inverse and the restricted
pullback. Over one active field the paired coordinate change gives
256 choices at each scalar. Thus with
$G(d,c,B)=\binom{d+c-2}{c-1}B^{d+c-1}$ the total number of source
patterns, including a possible zero, is at most
$$
       L=1+G(5628,128,16)+2G(2814,64,256)<2^{23896}.
$$
Each source pattern determines the five raw openings. The list may
depend on I and the point. We next bound how many x can have any
specified values of those openings.

### A five by five matrix at the actual point

Use the [partial opening map](../moving/points.hpp#L87). Let $W_h$
and $A_l$ be the position and lane weights over $K=\mathbb F_{q^4}$.
Each opening has 128 extension coordinates. For $r\in R,u\in J$ put
$$
 C_{r,u}=\sum_{h:\,256r+h-16768=11n+u}s_n W_h,\qquad
 N_{r,u}=\sum_{h:\,256r+h-16768=11n+u,\ s_n=-1} W_h
$$
using $0\le h<256$. The polynomial $\det C$ is nonzero for **every**
assignment of signs. In each line of the table set the two position
variables with the displayed powers to $1/2$, the other six to zero.
This selects four h values, namely zero, the two powers and their sum,
with equal weight. Their residues modulo eleven are distinct. In the
resulting support matrix there is exactly one perfect matching, given
in the last column in row order. Its product is $\pm4^{-5}$. Thus
a singular C costs at most $40/q^4$ per choice of a. Also require
the lane map $A(z)=\sum_{l=0}^{15}A_l z_l$ to be injective on the
sixteen-digit grid. Its one common exception is at most $4\cdot15^{16}/q^4$
by [the lane estimate](body.md#the-other-blocks).

### Counting ambiguity without assuming independent points

Supply the positive digits on I. In addition supply the vectors of
256 carry bits leaving slots of J except the last big slot 10. This
determines both signs on I in increasing digit order, using zero carry
at the start of a native group. It also fixes the incoming carries at
the starts of all five slots of J. For $i=0$ there are four top
planes on I and four supplied carry vectors. For $i=5$ the two
counts are both five. A top digit has at most five values in $[-2,2]$
by the centered word bound and the range of the ten preceding digits.
The number of supplied strings is therefore bounded by
$$
 H=\max_{p=4,5}8^{256(48-p)}5^{256p}2^{256p},\qquad
                 H/q^{2048}<2^{-28259}.
$$

For each extension index j in increasing order, the inputs in slot u
are the sixteen digits at positions $16j+l$. These all lie in one
native plane. Their incoming carries are now known. For a plane other
than the first in a slot, its predecessor is at the same word position
in the preceding 256-word plane, hence has already been processed.
A new native group resets its carry. The supplied outgoing carries
may impose extra consistency checks, which can be dropped in an
upper count.

Fix the true x and an index j. On good points let $m_j$ count the
choices of the $5\cdot16$ current positive digits giving the same five
extension values with the same incoming carries. Always include the
true choice. Set $m_j=1$ on bad points. Then
$$
           \mathbb E_{\rm point}(m_j-1)
              \le \frac{5\cdot44\cdot2^{112}}{q^4}.
$$
To prove this bound, write $\Delta d_u$ for the candidate differences
in the sixteen positive digits on slot u, and $\Delta c_u$ for the
differences in outgoing carries. The negative digit differences are
$-\Delta d_u-8\Delta c_u$. Agreement therefore requires the vector equation
$$
       C A(\Delta d)-8 N A(\Delta c)=0 ,
$$
where A applies separately to each slot. For any distinct candidate
this vector polynomial is nonzero. Select a changed lane and a position
of that slot in one of the five rows, and evaluate at the corresponding
Boolean point. A changed positive digit also changes the negative digit
because balancing the negation at fixed incoming carry is a bijection.
The resulting entry is nonzero whichever sign occurs.

Multiplying by $\operatorname{adj}C$ leaves at least one nonzero
polynomial, since $\det C$ is a nonzero polynomial. The u-th component
of the resulting identity uses only the sixteen candidate positive
digits at u and the outgoing candidate carries at all other slots.
The digits at u determine their own outgoing carries. There are at
most $5\cdot 8^{16}2^{64}=5\cdot2^{112}$ such descriptions. Each
nonzero polynomial so described has degree at most 44 and vanishes
at the point with probability at most $44/q^4$. For any one description
on a good point, C is invertible and fixes all five lane sums from the
carry vectors. Lane injectivity leaves at most one full candidate.
Counting only descriptions with a nonzero component polynomial proves
the expectation estimate.

By the arithmetic-geometric mean inequality the event
$\prod_{j=0}^{127}m_j>2^{4224}$ costs at most
$$
             \frac{5\cdot44\cdot2^{112}}{q^4(2^{33}-1)}
$$
for the fixed x. This uses linearity of expectation for the arithmetic
mean. All 128 positions share the same point.

On the retained event any one opening tuple and supplied string have
at most $2^{4224}$ possible x. Indeed process the coordinates as a
tree, assigning equal conditional weights to the available children.
Each retained path has weight at least $2^{-4224}$ by its actual
branch counts. The supplied digits and all answers recover all eleven
positive slots and hence x. Pruning inconsistent leaves can only improve
the bound. This uses the product estimate along each retained path,
without requiring that each separate branch count be small.

### Price

For each physical row the surviving list thus costs at most
$H L 2^{4224}q^{-2048}$, uniformly in the fixed reduction value if
one was needed. On the good x set first use the x-independent uniform
reduction law, then drop that set's indicator in this count. The total
raw cost for this case is at most
$$
 2^{-3800}+\frac{4\cdot15^{16}+10\cdot40}{q^4}
 +10\left(\frac{5\cdot44\cdot2^{112}}{q^4(2^{33}-1)}
         +\frac{H L 2^{4224}}{q^{2048}}\right).
$$
Together with $2^{-47}+2^{-83}$ for the earlier cases this is below
$4\cdot10^{-12}$ after the transfer of $251/250$ through L1. All
comparisons use the original point and proposal schedule.

## Replay

Use `bash check.sh` here with Python 3.10 or later. The
[main calculation](point15.py) parses the determinant table above,
checks the rank and mask cases, bounds the reduction exception and
computes the final charge with exact rational arithmetic. The
[second calculation](point15_control.py) reconstructs positions in
physical order, verifies the selected four-tap subcubes by forced-edge
deletion, replays both carry schedules, checks the shifted product
identities on coordinate inputs and tests the alternative-count
method exhaustively in a two-slot small-field example. It uses a
second calculation of the branch and total probability ceilings. These
are finite checks, with the rank and probability reasoning given above.
