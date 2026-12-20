# The two-lane rank obstruction

We prove the linear test used in the [opening calculation](opening.md).
This part concerns one Fourier frequency on the honest raw masks.
It allows arbitrary nonzero pairs of digit lanes, including pairs
proportional to each other.

## Which readings are available

Write $F=\mathbb F_q$, $q=2^{32}-99$, and
$S=F[Y]/(Y^{64}+1)$. In each root row take $Y=X^{32}$. In a
digit column j take the two coefficient polynomials $U,V$ at
residues $h,h+16$ modulo 32, $0\le h<16$. They have 64 coefficients
each. At least one must be nonzero. Every nonzero original lane
is a unit. In the two factors $Y^{32}=\pm\sqrt{-1}$ a zero
coefficient pair would give $a^2+b^2=0\bmod q$ with
$|a|,|b|\le64$, forcing both entries zero.

In the [Boolean selector argument](../oneextension/opening.md#why-one-frequency-suffices)
the same frequency acts on every S1 slot in a complete early row.
For block 12 these are rows 0–31, and for block 13 use 32–59.
They cover the half-open slot intervals
$[0,8192)$ and $[8192,15360)$. Thus all six slots of each j in
$[0,1365)$ and $[1366,2560)$ respectively are available. The
six may cross a row boundary. Each of the six tests holds
separately before recombining, so this does not matter.
Column 1,365 is split between the blocks and we omit it.

For fixed j and h the recombined responses are
$(\sum_i U_i M_i,\sum_i V_i M_i)$ where $M_i$ is the mask of
root row i in S. Recombination uses the [six actual digits](../reference/README.md#correction-to-the-root-response)
on a pass. Only after this implication do we omit the pass
condition. To study one row's **linear contribution**, write
$(UM,VM)$. This does not require individual summands to vanish.

Use physical index $16b+a$ with group $0\le a<16$ and orientation
$0\le b<8$. The four readings are given by
$\{e_0,e_2,e_1,e_1+e_3\}$ on the [packed cell](../law/prefix.hpp#L32).
Here the four e's are the [trace basis](../moving/points.hpp).
This is an invertible basis change over F. A frequency is a vector
$v\in F^{128}$. Add frequencies at identical physical positions
and exclude the zero vector.

**Claim.** The four scalar forms on M have rank at least two over
F, except possibly when the even orientations in the support
contain two labels a eight apart modulo 16 and the odd orientations
also contain two labels eight apart. In particular, this exception
requires at least four positions.

If there is just one nonzero lane use the
[single-source calculation](../oneextension/opening.md#dimensions-of-the-linear-tests).
We give the argument for two nonzero lanes next.

## A two-coordinate representation

The transpose of negacyclic multiplication by U in coefficient
coordinates is multiplication by $U^*=U(Y^{-1})$, since the
one-step signed shift has transpose its inverse. The same holds
for V. Apply the inverse of $U^*$ to the four coefficient vectors.
The first lane now contributes directly and the second is
multiplied by the unit $T=V^*/U^*$.

Put $Z=Y^2$ and $i=Y^{32}=Z^{16}$. The even algebra
$F[Z]/(Z^{32}+1)$ splits into two fields $E=F[Z]/(Z^{16}-i)$,
one for each value of i. Indeed the roots have order 64 and q
has order 16 modulo 64. Similarly Y has order 128 with field
degree 32. In a factor of S write $x+Yy$ as $(x,y)$ over E.
Initially work on both factors together. Define
$$
 J(x,y)=(y,2x),\qquad N(x,y)=(x,y-x),\qquad L=T\circ N ,
$$
where T acts by multiplication. Write A for the first-lane
coefficient vector of the $e_0$ reading and B for that of $e_1$,
before including the second lane. A comes from the even orientations
only and B from the odd ones. The normalized four readings are
$$
 A+LB,\quad JA+LJB,\quad B+L(2+J)A,\quad JB+LJ(2+J)A.       \tag{1}
$$

Here are the coordinate rules for reproducing (1). Group a of
the packed cell uses the eight logical positions
$4a+r+64s$, $0\le r<4$, $0\le s<2$. Give them local indices
$r+4s$. For an eight-entry reading row m its two polynomials,
before T, are
$$
 Z^a(m_0+i m_4,m_2+i m_6),\qquad
 Z^a(m_1+i m_5,m_3+i m_7).
$$
The [coordinate check](readings.py) applies the four trace maps
to the eight logical unit vectors. It verifies every coefficient
in (1) for each orientation and both signs of i. Extend by F
linearity and multiplication by $Z^a$. In the two factors together
the four even orientations of a group form a basis for its
four first-lane coefficients under $e_0$. The four odd ones
do the same under $e_1$. Consequently A is zero exactly when
the whole even part of v is zero, and likewise B for the odd part.
This basis test is over F before projecting to one factor.

If only A is nonzero, the first two readings are independent
since $J^2=2$ and 2 is nonsquare in F. If only B is nonzero
use the invertibility of L and the same argument. It remains to
consider A and B both nonzero.

## How low rank forces the two pairs

Let $K=F[t,\beta]$ with $t^2=2$, $\beta^2=2+t$. This is a field
of degree four. The norm of $2+t$ from $F[t]$ is 2, a nonsquare,
so $2+t$ is itself nonsquare. Act on the pair $(A,B)$ by
$$
       t(A,B)=(JA,JB),\qquad \beta(A,B)=(B,(2+J)A).
$$
These operations commute and satisfy the defining relations.
In particular a nonzero scalar acts invertibly. For $u\in K$
let $(A_u,B_u)=u(A,B)$ and set $R(u)=A_u+LB_u$ on both factors.
Equation (1) lists R on the basis $1,t,\beta,t\beta$.

If the rank is at most one then $u\mapsto(R(u),R(tu))$ has rank
at most two. Take nonzero u in its kernel. In each field E,
$$
      A_u=-LB_u,\qquad (LJ-JL)B_u=0.
$$
Write $T=c+Yd$. The matrices on E are
$$
  L=\begin{pmatrix}c-Zd&Zd\\ d-c&c\end{pmatrix},
  \qquad LJ-JL=\begin{pmatrix}c+(2Z-1)d&-Zd\\
                               2Zd&-c-(2Z-1)d\end{pmatrix}.
$$
The commutator is nonzero since T is nonzero and $Z\ne0$.
It anticommutes with J. Its kernel is therefore zero or a
J-invariant line. If $B_u=0$ then $A_u=0$ in this factor.
Otherwise $B_u$ is an eigenvector of J and $A_u$ belongs to
the same eigenline by the two kernel equations.

The inverse scalar $u^{-1}$ gives each of A and B as a linear
combination of $A_u,JA_u,B_u,JB_u$. This follows by expanding
in the same four-element basis and using $J^2=2$. Thus in each
factor A and B both satisfy $y=\lambda x$ for one of
$\lambda=\pm(1-i)Z^8$, whose square is 2.

Take a factor in which A is nonzero. Both coordinates have support
only in the group labels present on the even side of v. Multiplication
by $\lambda$ shifts every basis index by eight modulo 16 and
multiplies its coefficient by a unit. The two required labels
must both occur. Apply this argument to any factor in which B
is nonzero to obtain the odd pair. This proves the claim.

For an ordered tuple of at most four occurrences, a nonzero merged
frequency can have this support only for four distinct positions.
In the formal weights $w_a/224$ per position, $w_a$ is one on
multiples of four and two elsewhere. Orientation parity is fair,
and a group has weight $w_a/28$ given either parity. The exceptional
quartic weight is exactly
$$
      \frac{6}{16}
       \left(\frac{\sum_a w_a w_{a+8\bmod16}}{28^2}\right)^2
       =\frac{507}{307328}<.002.
$$
We charge the entire set, regardless of whether the frequency
actually loses rank.

## Different root rows

In a given opening block suppose every root row has some nonzero
digit column in its covered interval. For any prescribed vector
of simultaneous linear tests, stack the equations across all
covered columns and lanes. Let $T_i$ be the resulting map on the
mask of row i. Each $T_i$ has at least the rank supplied by its
own nonzero pair of lanes. The witnesses need not agree between
rows. Use the same argument for a stack of proportionality tests
whenever the stated rank is certified for each row.

Let G be the common F-vector target space and
$\phi_i(\chi)=\mathbb E\chi(T_i M_i)$ on its character group.
For the original raw masks these are real by sign symmetry.
Fourier inversion, independence of the row masks and the
arithmetic–geometric mean inequality give, for any prescribed z,
$$
 \Pr\left[\sum_i T_i M_i=z\right]
 \le \frac1{|G|}\sum_\chi\prod_i |\phi_i(\chi)|
 \le \frac1{1024}\sum_i\frac1{|G|}\sum_\chi\phi_i(\chi)^{1024}
 = \frac1{1024}\sum_i \Pr[T_i R_0=0],
$$
where $R_0$ has the law of a sum of 1,024 independent masks.
The last equality uses the even exponent and the identical raw
mask laws. Thus [the single-map atoms](../oneextension/masks.md#atoms-of-prescribed-linear-observations)
apply without a cost for choosing witnesses. This argument is
on the original joint mask law. It places no distribution on
inputs, on frequencies within a term or on selected proposals.

## Lean scope

[TwoReadings](TwoReadings.lean) verifies the rank-to-kernel step,
the commutator identities and the common eigenline conclusion under
the turn, reading and inverse-span hypotheses. The proof above
supplies those hypotheses, field degrees and group support.
[ManyRows](ManyRows.lean) proves the product inequality by binary
subdivision and its sum over frequencies for 1,024 rows. Apply it
to $|\phi_i|$ after bounding each sum by the common atom bound
times $|G|$. The [seven reports](axioms.log) cover these lemmas.
The Fourier inversion, packing and probability applications are
written proofs with separate arithmetic checks.
