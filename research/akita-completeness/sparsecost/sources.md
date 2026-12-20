# One side of the two response channels

Use the [fixed input and ordinary query](README.md) on the honest ideal
experiment. Write $q=2^{32}-99$. The common digit row V is nonzero with
support in at most 27 consecutive columns. Input row i is $s_i V$ with
$s_{i+8}=s_i\in\{1,-1\}$. Write $U_c$ for the uniform setup entries in
$F_q[X]/(X^{2048}+1)$ and $x=\sum V_c U_c$. One nonzero short polynomial
is a unit, so x is uniform and $T_0[i]=s_i x$.

Use the [prospective proposals](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2)
before selection. Keep an L0 pass where needed. The ordinary root
partial E0 is determined by the input and ordinary point. Its 256-word
array in each root row has that row's sign by linearity. In particular
the string of 256-word arrays repeats after eight rows. Its radix-eight
expansion at width 256, with eleven digits and groups of eight planes,
therefore has period eleven in big cells in the E0 interval. A nonzero
E0 gives at least one nonzero cell per period. This argument permits
different digit strings for the two signs.

## The late products

For a physical column j and plane $d=0,1,2$ the two channels use
$v=171(j-d)\bmod512$ and $v+512$. A single side means one of these,
denoted w. In block b its input has index $1024b+w$. On the T1 interval
write
$$
         1024b+w-15808=128r+t,\qquad 0\le t<128 .
$$
The cell is one digit on 128 different words of product row r. The
[placement rule](../fiveactive/moments.md#local-projections) gives the
word half $2\lfloor t/16\rfloor+(t\bmod 2)$.

Use blocks 24–28 for all requests. In one pair these ten rows lie
between 68 and 108 and have distinct residues modulo eleven. For
a **single** side include block 23 as well if E0 is nonzero. Its
row is between 60 and 68. The following comparisons hold outside
one exceptional set.

* The ten products from 24–28 are uniform together on a fiber at
  fixed x and setup-independent coins. Use this for the high energy.
* For nonzero E0 the six products from 23–28 on one side are
  uniform together on such a fiber. Only five are needed on one side
  for zero E0. Use these comparisons for the signed middle powers.
* For a low and a middle pair in the same column one can select two
  blocks from 24–28 with all eight row indices distinct modulo eleven.
  For a single pair any two of these blocks give four distinct rows.
  The [two-block low comparison](../middlepartial/sources.md#all-physical-placements)
  therefore applies. The integer low residue is the actual residue
  on a pass.

To prove the comparisons choose eleven consecutive columns in
$[128,256)$ avoiding the support of V. Such a choice exists even
if the 27-column interval cuts the range in two. The eleven setup
entries in those columns stay free given x. In rows 65–108 each
address there reads the digits of a signed x, at slot
$u=(256r+c-16768)\bmod11$. Row 65 is used only on its second half.
One chosen slot u occurs in distinct columns in rows of distinct
residues. The corresponding positions carry signs in $\{1,-1\}$.

If a row from 60–64 is also required, there is only one such row.
Choose a column on which this E0 row is nonzero. Choose u to avoid
that column in all five other rows. This excludes at most five
choices of u. Otherwise take slot zero. The selected image rows
have different residues in each of the comparisons, including
the row from block 23 when it is an image row.

### Varying one slot in both signs

Among the eight planes of slot u choose a plane h such that
$d=(8u+h)\bmod11\le7$. At the corresponding group
$\lfloor(8u+h)/11\rfloor$ of 256 native words, vary radix-eight
digit d. Put $a=8^d$. For a word z fix its residue modulo a, then
split the resulting arithmetic progression into intervals on which
the digits above d of both signs stay fixed. Indeed the two upper
quotients are
$$
   \left\lfloor\frac{\pm z+4\sum_{\ell=0}^d8^\ell}{8a}\right\rfloor .
$$
For either sign on each residue this gives at most the progression
length divided by eight plus two pieces. The common refinement
therefore takes at most $q/4+4a<q/3$ pieces altogether. The lower
digits are fixed. Each step changes digit d by the corresponding
sign on the piece, by the [balanced digit identity](../repeatcost/response.md#using-signs-without-duplicating-a-word).

Fix the other words and a product of pieces. The changes of these
256 digits form one polynomial parameter, times a fixed monomial.
It separates all choices in either of the degree-1,024 fields since
the varying polynomial has degree below 256. Use the minor on the
distinct pivot columns, adding the reserved E0 column when required.
Its leading term is a signed monomial times the reserved entry, or
just a signed monomial without E0. The reserved entry is a short
unit. Thus the determinant has at most ten exceptional parameter
values per field. Surjectivity on this minor gives the stated uniform
product law. The ten-row comparison gives the shorter low projections
when the latter are subsets of the ten. For the mixed eight-row tests
use the same minor construction for the actual indices chosen.

There are 512 ten-row lists, 1,024 six-row lists at most, and
512 mixed low lists. The [finite check](sources.py) verifies the
placements, availability of the plane, and the raw union bound
$2\cdot2048\cdot10\cdot3^{-256}<2^{-380}$. Count the lists for
the **fixed** request. No union over sign patterns or inputs is needed.
Use the retained, unnormalized comparisons before imposing any
other observations.

## Four earlier low cells

On either side w, the first twelve blocks include four L1 low cells.
Indeed for index $i=1024b+w<12288$ their digit is
$\lfloor i/16\rfloor\bmod3$. Each such cell uses 128 consecutive
coordinates in a single L1 response column $c=\lfloor i/48\rfloor$,
before [packing](../law/prefix.hpp#L32). The old shifts and late
shifts belong to distinct L2 masks. No independence between L1
response cells is needed.

For a nonconstant character $\lambda$ on one such cell modulo 16
condition on the setup, L0 masks and other inputs before the raw L1
masks. Bound the modulus after averaging those L1 masks by $B_\lambda(x)$,
the product of the absolute contributions of the 44 image slots
in column c. All other L1 rows contribute at most one even if their
inputs depend on the setup. The 44 slots are in distinct mask rows.
Each slot number occurs four times with root indices differing by
256 and hence the same sign. The [mixed-sign digit comparison](../repeatcost/response.md#using-signs-without-duplicating-a-word)
allows independent lower digits and top parity on a grid containing
the actual x. The [low-cell proof](../earlierenergy/earlier.md#the-eight-low-l1-cells)
and its [four-copy specialization](../carriedcost/repeated.md#the-earlier-l1-low-and-middle-cells)
give
$$
     \mathbb E_x B_\lambda(x) \le
     \rho\,2^{-390},\qquad \rho=(2^{32}/q)^{2048}.
$$
In particular, the 98 retained forms per slot give
$(3/5)^{98\cdot11/2}$ for nonparity. For parity use
$(2^{-91})^{11/2}$. These estimates concern an absolute comparison
conditional on x followed by its average. We make no pointwise
uniformity claim for an observed x.

Let $0\le f\le1$ be a fixed function on the 128 low residues.
With the normalized transform, the raw conditional mean is at most
$$
   \widehat f(0)+\sum_{\lambda\ne0}|\widehat f(\lambda)| B_\lambda(x).
$$
The sum of absolute coefficients is at most $16^{128/2}=2^{256}$
by Parseval and Cauchy. The second term thus has x-mean at most
$\rho\,2^{-134}$. This bound depends on x alone before taking the
mean. It permits the late comparison at fixed x, even though the
other L1 rows can use the same setup.

## The single-side phase

Use the [nonnegative shift factors](../middlecost/middle.md#paying-a-mixed-fourier-term-on-the-reached-law)
for m nonconstant sites on one side, with $1\le m\le4$. Keep the
$n=5$ or 6 late blocks and the four earlier low blocks. Write L
for the product of the late factors and $G_b$ for that of one
earlier block. The remaining factors are at most one. At order
$s\ge1$ the required envelope to the power s is bounded by
$$
          L^s\prod_b G_b^s \le \frac14 L^s\sum_b G_b^{4s}.
$$
For each summand average over the raw L1 masks first. The late
cells use no L1 masks. Apply the preceding Fourier bound to
$f=G_b^{4s}$. After this step the late variables can be averaged
on their comparison at fixed x. Drop the retained indicator on
the remaining nonnegative function of x, then average x.

For a site with label k and j occupied locations in its residue
class, let $l_i$ and $u_i$ be the weights at k returned by
[book.phase](../middlecost/book.py) on $(m,m,1,s,n,\mathrm{False},j)$
and $(m,4m,1,s,4,\mathrm{False},j)$, divided by its grid unit.
The independent-coordinate powers in the two calculations are
$2ms$ and $8ms$. The four in the last block count restores the
power from one block raised to $4s$. In particular
$\widehat f(0)\le\prod_i u_i^s$. With selection the overall bound is
$$
       \frac{201}{200}\prod_i l_i^s
         \left(\prod_i u_i^s+2^{-134}\right).
$$
Indeed $(251/250)\rho (2^{32}/q)^{6\cdot128}<201/200$.
Hölder on the two summands in parentheses bounds the s-th root
of that factor by $\prod_i(u_i^{ms}+2^{-134})^{1/(ms)}$.
[include_bias](single_side.py) rounds each root upward by an
integer power test. This is the only extra low-cell error.
