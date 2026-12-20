# The sparse normal directions

Use the [original lane list](../fiveactive/sources.md#the-root-test)
of a fixed repeated row, with rank at least two. In this note
$F=\mathbb F_{19}$, $S=F[Y]/(Y^{64}+1)$, $Z=Y^2$ and $T=Y^{32}$.
Write $L\subseteq S$ for the F-span of the **involuted** list,
substituting $Y^{-1}$ in each entry. We use the two degree-32 fields
$K$ obtained from $Y^{32}\pm6Y^{16}-1$. Involution permutes them.
Each even subfield E consists of the even powers and has degree
16 over F, by the even irreducible polynomial. In particular
$K=E\oplus YE$. The involution over E, written with a bar,
takes Y to $-Y$. Its use below is separate from the initial inversion
of the lane list. On the full ring the even subalgebra is the product
of the two E fields.

Choose $l_1,l_2\in L$ whose images are independent over F in each
of the two K fields. For $l_1$ avoid the two projection kernels.
For $l_2$ avoid the inverse images of the two projected lines through
$l_1$. Each choice avoids two proper subspaces, which cannot exhaust
the vector space. Use the **same two vectors** in both factors.
In each factor put $x=l_2/l_1\notin F$.

## The two axes of each parity

The [opening reduction](opening.md) supplies, for a chosen physical
parity, coefficient vectors $w,w'$ in S of the form
$$
      w=A+YB,\qquad w'=B+2YA
$$
with A and B in the even subalgebra. The equations in the raw mask
sum have coefficient span containing the four vectors
$w l_1,w l_2,w'l_1,w'l_2$. Call the dimension of this smaller span
the test rank. All ranks here are over F.

Write the physical index as $16j+a$, $0\le j<8$, $0\le a<16$.
A physical coefficient of one gives the following w. Multiply
the indicated axis by the indicated monomial. This table follows
from [packing](../law/prefix.hpp) and the four basis maps as
verified in [controls_two.py](controls_two.py).

| Physical parity | Axis | Orientations j | Corresponding monomials |
|---|---|---|---|
| Even | $1$ | 0, 4 | $Z^a,TZ^a$ |
| Even | $Y(1+T)$ | 2, 6 | $Z^a,TZ^a$ |
| Odd | $1+Y(1+T)$ | 1, 5 | $Z^a,TZ^a$ |
| Odd | $1+Y(1-T)$ | 7, 3 | $-Z^a,TZ^a$ |

Indeed the four inputs for a fixed a are the coefficients at
$2a,2a+1,32+2a,33+2a$. The first coefficient row
$(a_0,b_0,c_0,d_0)$ becomes $(b_0,2a_0,d_0,2c_0)$ in the second
direction. The two maps are the identity after packing and $e_2$
after packing for even j. For odd j they are $e_1$ and
$e_2 e_1=e_1+e_3$ after packing.

In each physical parity write $w=u h_1+v h_2$ with the two axes
from the table and even-subalgebra coefficients u and v.
They are coordinates in either K over E. Indeed $T^2=-1$ and the
basis determinants are $1+T$ and $-2T$, both nonzero. Within an
axis the 32 signed monomials are a basis on the full even subalgebra.
In either E any two distinct such monomials are independent over F.
Z has order 64 and a power of Z lies in $F^\times$ only if its
exponent is a multiple of 32. In particular a nonzero linear
combination supported on one or two positions does not disappear in
either factor.

Call a direction pure if one of u and v vanishes in the full ring,
and mixed otherwise. For a mixed direction supported on at most four
physical positions the smaller axis has at most two positions.
Its coefficient is nonzero in both factors, so w is nonzero in both.

## Ratios in a factor

When w is nonzero in K, put $r=w'/w$. The map
$$
              [A:B]\longmapsto r=\frac{B+2YA}{A+YB}
$$
is injective on the projective line over E, since $1-2Y^2\ne0$.
It also determines the axis direction $[u:v]$. Direct expansion gives
$$
           2-r\bar r = \frac{1+2Y^2}{2Y}(r-\bar r).
$$
If $r\in E$ then $r^2=2$, so in all cases $r\notin F$ because
2 is nonsquare in F. These exceptional r are in the unique quadratic
subfield of K. Every other r has degree 32 over F, since all proper
subfields of K lie in E.

In this factor the test rank is the dimension of
$\langle1,x,r,rx\rangle$. Deficiency requires
$$
                r=\frac{ax+b}{cx+d}
$$
with a,b,c,d in F and $\Delta=ad-bc\ne0$. The denominator
cannot vanish for a nontrivial relation, and determinant zero would
force r into F. If x is quadratic the projected rank is either four
or two. The subspaces $\langle1,x\rangle$ and $r\langle1,x\rangle$
are lines over the quadratic field, so deficiency requires one of
the two exceptional ratios $r^2=2$. If x is not quadratic,
deficiency forces r of degree 32 and the projected rank is three.
In fact rank two would make $\langle1,x\rangle$ closed under
multiplication by r, impossible at that degree.

### At most forty projective matrices

Suppose x is not quadratic. The ratio identity forces
$$
 U x\bar x+V(x+\bar x)+W=\frac{1+2Y^2}{2Y}(x-\bar x),
 \qquad
 (U,V,W)=\frac{(2c^2-a^2,\,2cd-ab,\,2d^2-b^2)}{\Delta}.
$$
The F-span of $1,x+\bar x,x\bar x$ has dimension at least two.
Otherwise x would satisfy a quadratic over F. The displayed affine
condition on $(U,V,W)$ thus cuts out at most a line in $F^3$.
Also $UW-V^2=-2$. There is no full affine line on this surface.
A nonzero direction would have to be a rank-one symmetric matrix
and be tangent to the surface at a point. Such a direction would
provide a nonzero isotropic vector for the adjugate of the point
matrix. Its determinant is $-2$, so that binary form is anisotropic
over F. Consequently a line gives at most two points.

Each point has at most 20 projective preimages. Indeed equality
of the normalized matrices $M^t H M/\det M$ for
$H=\operatorname{diag}(-1,2)$ means the left quotient R satisfies
$R^t H R=(\det R)H$. It has the form
$\left(\begin{smallmatrix}m&2n\\ n&m\end{smallmatrix}\right)$.
This gives 20 projective choices. The [finite control](controls_two.py)
enumerates 6,840 projective invertible matrices, checks 342 images
with multiplicity 20 and excludes each of the 20 rank-one directions
at every image. There are at most 40 projective matrices for a
deficient test at the given x.

## Consequences across the two factors

If either projected x is not quadratic, fix such a factor. For a
mixed direction of test rank below four, w is nonzero in both
factors. The single linear relation on the four vectors gives the
**same** projective matrix in the two factors. At the fixed factor
there are at most 40 choices, and for each choice the two values of
r are determined. Therefore there are at most 40 pairs of possible
axis directions $[u:v]$ across the two fields. Test rank is at
least three. If both x are quadratic, at most four pairs of axis
directions are possible and test rank is at least two.

For a pure direction, whenever w is nonzero the even axes give
$r=2Y,1/Y$ respectively. The odd axes give
$r=(s+2Y)/(1+sY)$ with $s=1+T$ or $1-T$. All four ratios have
degree 32. For the odd axes this uses $s^2\ne2$ and the ratio
identity, or comparison with its conjugate. Thus in the quadratic
case every pure direction has test rank four.

At the fixed nonquadratic factor, at most **one** physical parity
can have a deficient pure direction with w nonzero. Otherwise both
an even ratio and an odd ratio would be fractional-linear images of
the same x under invertible matrices over F. This would make
$(s+2Y)/(1+sY)$ a fractional-linear image of Y over F. Comparing
coefficients after cross multiplication over the quadratic subfield
is valid since Y has degree 16 over that subfield. The two invertible
matrices would have to be proportional. This is impossible since
$s=1\pm T$ is outside F. The exceptional pure directions on the
other parity can only disappear in the fixed factor. With k
positions on an axis their projective count is at most
$(19^{\max(k-2,0)}-1)/18$ by the independence of each pair of
monomials. In the remaining factor such directions still have
test rank at least three.

These statements classify possible drops in a test on the fixed
input. They impose no extra test or sampling rule in the prover.
