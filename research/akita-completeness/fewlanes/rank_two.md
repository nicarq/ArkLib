# A further rank-two test

Use the repeated-row conditions, the **previous** modulo-19 list
test and pricing in [pricing.md](pricing.md#the-previous-rank-test-also-improves).
This sufficient condition is independent of the new local high-slot
test. It gives the rank-four price even with only two active listed
lanes when they pass a short calculation. Keep the same hypotheses
on early products, images and the fixed ordinary query.

## The pair of coefficient rows

Use the involuted list L in the degree-64 negacyclic ring over
$\mathbb F_{19}$ as in the previous rank proof. On either physical
parity the first row w and its second direction $w'$ have the
following form in logical coordinates.
$$
    w=A+YB,\qquad w'=B+2YA,
$$
where A and B use only even powers. In fact on the four inputs at
$2a,2a+1,32+2a,33+2a$ the first coefficient row $(a_0,b_0,c_0,d_0)$
becomes $(b_0,2a_0,d_0,2c_0)$. For even physical indices the two maps
are P and $e_2P$. For odd physical indices they are $e_1P$ and
$(e_1+e_3)P$. [rank_two.py](rank_two.py) checks all eight orientations
against the [packing matrices](incidence.py).

In each factor $Y^{32}\pm 6Y^{16}-1$, the even powers form the
degree-16 subfield and $1,Y$ are a basis over it. Indeed the modulus
is even and irreducible of degree 32, and the even powers reduce to
the span of $1,Y^2,\ldots,Y^{30}$. Put $Z=Y^2$ in this subfield.
In each factor choose two elements $l_1,l_2$ in the projected span
of L. The choices may differ by factor.

## The certificate

Write $l_i=C_i+YD_i$ in that basis. Form four subfield vectors
$$
 \begin{aligned}
 n_1&=C_1^2-ZD_1^2,& n_2&=C_2^2-ZD_2^2,\\
 n_3&=2(C_1 C_2-ZD_1D_2),&
 n_4&=(1+2Z)(C_1D_2-D_1C_2).
 \end{aligned}
$$
For every projective class $(a,b,c,d)$ over $\mathbb F_{19}$
require
$$
 (a^2-2c^2)n_1+(b^2-2d^2)n_2+
           (ab-2cd)n_3+(ad-bc)n_4\ne0 .
$$
Only 362 different projective coefficient vectors occur, checked
by enumeration. In particular linear independence of the four n
vectors suffices because 2 is nonsquare.

To verify the criterion choose a factor on which w is nonzero.
A linear dependence of $wl_1,wl_2,w'l_1,w'l_2$ would give
$wl+w'l'=0$ with $l=a l_1+b l_2=C+YD$,
$l'=c l_1+d l_2=E+YF$. Equating the two parts gives the matrix
$$
       \begin{pmatrix} C+2ZF & ZD+E \\ D+2E & C+F \end{pmatrix}
          \begin{pmatrix} A \\ B \end{pmatrix}=0 .
$$
Its determinant is exactly the displayed combination of the n
vectors, so it cannot vanish. Thus the tests on the raw mask sum
have rank at least four for each projective normal in the old count.
There is no additional probability cost and no union over the
362 coefficient classes. They certify one rank inequality on the
fixed input. The original noninvariance proof applies since the
certificate already implies at least two independent lanes in each
factor.

## Examples and replay

For a pair of involuted monomials the common shift and nonzero
scalars may be removed, since they scale or reorder the four rows
within this fixed test. For $l_1=1,l_2=Y^j$ with $0\le j<64$,
both factors pass at every j except $0,1,16,32,48,63$. Failing this
test leaves the input undecided.

As a separate example take period one and
$P_0=7(1-XY^{62}-XY^{61})$, $Y=X^{32}$. Repetition over all five
radix-128 digit columns is admissible because
$7\sum_{i=0}^4 128^i<q/2$. Its two active lanes have squared norms
49 and 98 and its old lane rank is two. After involution they give
$1,Y^2+Y^3$ up to the common factor 7. The four n vectors are
independent in both fields. Since the polynomial survives modulo
three and has the earlier even support, use the three-template even
rank-four line in [the price log](replay.log). It gives 75,183 ppb
expected response and 2,825,860 ppb direct exhaustion.
The [refined opening proof](../twoextension/opening.md) also applies.
Its [rank-four, three-template even line](../twoextension/prices_two.log)
gives 45,888 ppb for the same response and 2,797,372 ppb for direct
exhaustion. The [Lean identities](../twoextension/LanePair.lean)
`AkitaLanes.expand` and `AkitaLanes.zero_direction` check the
determinant expansion and the elimination of a nonzero direction
under the nonvanishing hypothesis.

Run `python3 -B rank_two.py` with SRC as for the main replay.
[The output](rank_two.log) checks the two orientation maps, the
coefficient enumeration, both shift lists, and the mixed example.
