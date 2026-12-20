# Two facts about the honest L0 mask sum

Write $q=2^{32}-99$ and $R$ for the sum of the 1,024 independent
stride-32 masks, in 64 integer coordinates. Use the raw law before
any stopping or selection. A fixed row sign may be absorbed into
every sign of its mask, since the signs are independent fair bits
conditional on all supports and magnitudes.

## Exchanges and the early cyclic rows

Take a fixed nonzero row with digit-column period p, where $p\le40$
has odd part at most nine. The last copy of a period can be partial.
Use the [six-slot encoding](../fiveactive/sources.md#the-common-mask-sum)
on an L0 pass. We show that the repeating $6p$-slot string is not
invariant under translation by $g=\gcd(256,6p)$, except on raw mass
below $2^{-53}$. This part needs no lane rank or position test.

Choose a lane h, $0\le h<32$, for which the polynomials
$U_j=P_{j,h}(Y)$, $Y=X^{32}$, are not all zero. The product at j is
$Z_j=U_j R$ in $\mathbb Z[Y]/(Y^{64}+1)$, with no wrap modulo q.
Write $d_{j,m}$ for its six actual balanced radix-eight digit
polynomials. Let $F_j=d_{j,0}+8d_{j,1}$. Choose $\delta$ with
$6\delta\equiv 2\bmod g$, possible since g is a power of two
and $\gcd(6,g)=2$. All column indices here are taken modulo p.
Invariance makes $d_{j,2},d_{j,3}$ equal to the first two digits
at $j+\delta$, and likewise the last two at $j+2\delta$. Hence
$$
 Z=(I+64P+4096P^2)F,\qquad (PF)_j=F_{j+\delta}.
$$
For every coefficient vector v the operator on the right expands
the maximum norm by at least $4096-64-1=4031$, by the reverse
triangle inequality. It is invertible over the rationals. Apply its
inverse to U and take any nonzero resulting polynomial W. All 64
of its coefficients have magnitude at most $64/4031$. Invariance
therefore requires **all coefficients of WR integral**.

Use the [unit-versus-zero exchanges](../fewlanes/projection.md#a-choice-of-pivots-and-exchanges)
between 60 distinct pivot positions and a common reference position
outside them. In order, take the first available mask for the current
pair and advance to the next pair, using one mask at most once.
The availability probability at each step is at least
$2\binom{62}{30}\binom{30}{10}/2^{87}>.175$, independently of
past choices. Retain the sign of the unit wherever it moves. This
exposure is invariant under all the selected swaps. Given everything
else the 60 orientations are independent fair bits on success.
By reversing a bit when the unit is negative we can write
$$
             R=R_*+\sum_{i=1}^{60} b_i(e_i-e_{\rm ref})
$$
for the corresponding coordinate vectors.

For equal Hamming weight two different assignments give a nonzero
difference of Euclidean norm at most $\sqrt{60}$. Every coefficient
of its product by W has magnitude at most $512\sqrt{60}/4031<1$.
If both assignments gave integral products this difference product
would vanish. This is impossible because $Y^{64}+1$ is irreducible
over the rationals by Eisenstein at 2 after translation by 1.
There are at most 61 assignments giving integral products. The
exception is bounded by
$$
      61/2^{60}+\Pr[\operatorname{Bin}(1024,.175)<60]<2^{-53}.
$$
The [early two-row argument](../fiveactive/sources.md#two-early-rows-and-ten-late-rows)
from noninvariance onward now applies in both large factors.

## Atoms of prescribed linear observations

For any fixed rank-t matrix A over $\mathbb F_q$ with 64 columns,
and any prescribed output, the following bounds hold on the
unconditional raw mass.

| t | Upper bound on one atom of AR |
|---:|---:|
| 2 | $1/6100$ |
| 4 | $1/18000000$ |
| 6 | $1/27000000000$ |

Taking any t independent rows gives the same upper bounds at higher
rank. All uses are at fixed directions, before observing R.

### A one-coordinate estimate

Conditional on all magnitudes the signs at different positions are
independent. With a units and b twos at one position, its characteristic
function on the q-grid has magnitude
$|\cos(2\pi k/q)|^a |\cos(4\pi k/q)|^b$. For $1\le d\le64$
let $C_d$ be the average of the d-th power of this magnitude.
In this average we may use $x=\pi k/q$ on the centered k grid
in place of $2\pi k/q$, since multiplication by two permutes the
residues and the absolute values have period $\pi$.

On $|x|\le\pi/4$ use $\cos x\le\exp(-x^2/2)$ also at $2x$.
On the rest use $2^{-ad/2}$. Bounding the decreasing Gaussian grid
by its integral plus the central term yields
$$
        C_d\le q^{-1}+\sqrt{\frac{2}{\pi d(a+4b)}}+2^{-ad/2}.
$$
Use $C_d\le1$ if this is weaker or undefined. In particular $C_1$
bounds a single atom. If a unit is present, the bound on one
integer atom can also be used modulo q since the signed sum lies
in $[-2048,2048]$.

The following sixth-moment estimate allows deleting up to one unit
at a position and no two, as in the exchanges below.
$$
                \|\sqrt d C_d\|_6\le .0256 .
$$
For the verification, use the [two support marginals](../fewlanes/projection.md#averaging-over-the-supports)
of at least .484 and .133. For $u=300,305,\ldots,495$ set
$v=\max(0,133-\lfloor4(495-u)/5\rfloor)$. Apart from probability
at most the sum of the lower binomial tails for fewer than $u+1$
units or v twos, we can use
$$
     \sqrt d C_d\le 8/q +\sqrt{2/(3.141(u+4v))}+8/2^{150}.
$$
Starting at $8^6$, charge each decrease of the sixth power at the
corresponding failure probability and add the last sixth power.
The integer check gives less than $280148091\cdot10^{-18}$.
These marginal bounds do not need independence across positions.
For an incomplete exchange procedure one may bound the retained
submeasure by the same marginal estimates, since every claimed
failure implies the corresponding event in the original support.

### Applying the estimate

If A has a zero column, choose it as the shared reference and choose
t independent pivot columns. Carry out the same t exchanges. Fix
the nonpivot signs other than the selected units and keep the signs
of the exchanged units with them. The reference is invisible.
The prescribed output fixes the t pivot sums modulo q and hence
as integers. Their parities determine all t exchange bits, surviving
at cost $2^{-t}$. The remaining pivot signs have independent laws
given this exposure. The upper bounds from their residual magnitudes
are invariant under the selected swaps. By Hölder and the sixth
moment above, the resulting atom is bounded by
$$
  (.0256/2)^t + \Pr[\operatorname{Bin}(1024,.175)<t].
$$

If there is no zero column, take t independent rows in reduced form
with t identity columns. Partition the 64 columns by their first
nonzero row. Each part has size $d_i\ge1$. Expose parts in order.
The next row after the earlier parts uses a nonzero coefficient on
every variable of its part and none in the later parts. Conditional
on magnitudes, Fourier inversion and Hölder on the frequency grid
bound its atom by the geometric mean of the $C_{d_i}$ for its
positions, since nonzero scalar factors permute that grid. Multiply
the bounds and average by weighted Hölder over the supports, using
exponents $t d_i$ at each position of part i. We obtain
$$
   (.0256)^t /\sqrt{\prod_i d_i}
       \le (.0256)^t / \sqrt{65-t}
$$
because $\prod_i (1+(d_i-1))\ge1+\sum_i(d_i-1)$.
Both cases give the table in [incidence_one.log](incidence_one.log).
