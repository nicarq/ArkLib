# Source conditions and early masks

Use the repeated row, period and fixed ordinary query of
[the previous source test](../fiveactive/sources.md#the-root-test).
Thus $p\le40$ has odd part $u\le9$ and every polynomial entry equals
$P_{j\bmod p}$ with its actual integer coefficients. Let
$P_{j,h}(Y)$ denote the 64 coefficients with exponent h modulo 32.
Set $g=\gcd(256,6p)=2p/u$ and $m=6p/g=3u$.
The first 60 S1 rows see consecutive groups of 256 positions of a
repeated $6p$-slot string. All indices are zero-based.

## A local test on the digits

Choose one column j and a lane $0\le h<16$. Write
$U=P_{j,h},V=P_{j,h+16}$. Choose a column k in the period satisfying
$$
         6k+4\equiv 6j\pmod g .
$$
Require both $P_{k,h}$ and $P_{k,h+16}$ to have squared Euclidean
norm at most 28. Either may be zero. The choice forces the same
congruence with 5 and 1 in place of 4 and 0. There is no size condition
on U or V unless the same column is used for k.

Use one of these four cases for logical positions inside a 128-cell.

| Case | Entries of one adjacent pair | Input condition |
|---|---|---|
| Even | $(UR,0)$ | $V=0$ and U has an odd coefficient |
| Odd | $(0,VR)$ | $U=0$ and V has an odd coefficient |
| Twin | $(UR,UR)$ | $U=V$ with an odd coefficient |
| Both | $(UR,VR)$ | The joint test below |

The entries refer to the words **before** radix-eight expansion.
The [projection comparison](projection.md) gives a fixed-parity bound
in the first three cases. It gives the stronger free-parity bound if
the nonzero lane has odd coefficient sum. More generally the free
test can be checked directly on the required projections.

For the last case take any set of one to four distinct group indices
$a\in\{0,\ldots,15\}$. Project both $UR,VR$ onto the four indices
$$
                2a,2a+1,32+2a,33+2a
$$
per group. Require the resulting matrix M to satisfy $M(H)\supseteq2G^n$
in the notation of the projection comparison, with n the number of
projected words. To use the free-parity line require $M(H)=G^n$.
This is a test only on the fixed input. A single group has eight
words and at most 32 are tested at once. One may also use the first
three cases with n equal to four times the group count.

## Exceptional mass

With R the 1,024-mask sum, the actual L0 words in these lanes are
negacyclic products over the integers. See [the degree and magnitude
bounds](../fiveactive/sources.md#the-common-mask-sum). The six
radix-eight digits on an L0 pass lie in $[-4,3]$. We can read the
first two as residues of an unrestricted raw product.

For either lane at k, let $L$ be its squared norm. At a fixed
coefficient every mask contributes a signed sum. Given the
magnitudes, its exponential moment at t is at most
$\exp(t^2 W/2)$ by $\cosh x\le\exp(x^2/2)$, where W is the sum of
squares of the magnitude-weighted coefficients. One has
$0\le W\le4L$ and $\mathbb E W\le3L/2$, since the probability of
a two in any position is at most
$\binom{63}{31}\binom{32}{9}/2^{87}$. Hoeffding's lemma on W
and independence **across masks** give, for either tail beyond 1,755,
$$
  \exp\{1024(3Lt^2/4+(4L)^2t^4/32)-1755t\}<1.5\cdot10^{-15}
$$
with $L\le28$ and $t=1/25$. Thus outside the sum over 256 signed
tests, digits 4 and 5 at k are zero on both lanes. The balanced
four-digit interval includes $[-1755,1755]$.

The two low digits at j are not identically zero on these lanes
except on mass at most $10^{-17}+(1.02/32)^{16}$. Use any 16
coordinates allowed by the test. Therefore the string cannot be
invariant under translation by g. Use the [two early products and ten
late products](../fiveactive/sources.md#two-early-rows-and-ten-late-rows)
from that point of the earlier proof, which requires only this
noninvariance. All root images agree. Their common uniform value can
still be held fixed by repairing at the tail. Retain the original
comparison for the other openings, the common-image earlier cells,
the separate low projection and the earlier high projections.

One detail about zero columns of the opening is useful. If a scalar
column of the complete affine difference matrix at block 12 or 13 is
zero, its opening value is a constant C. The underlying packed words
in direction one (the identity) all equal C, an integer in $[-16,16]$.
In a full early row, recombining the eight radix-16 digits and four
basis arrays makes the corresponding raw packed E1 partial
$C(\sum_{r=0}^7 16^r)(\sum_{t=0}^3 e_t)$ in the extension field.
A Boolean evaluation of the common point selects lane h and a zero
slot at k in that same row. This exists since $6p\le256$. The two
sums are nonzero, so for $C\ne0$ the resulting polynomial identity
fails there. The degree-twelve estimate costs at most
$256\cdot33\cdot12/q^4$ over both blocks before selection.
Consequently the constant columns are zero outside this loss. We
drop their negative centered contributions when taking the passing
upper bound.

[mask_law.py](mask_law.py) checks the exceptional mass. It includes
the optional extra scalar test below, the earlier support allowance
$2^{-84}$, the optional $2^{-50}$ three-template test and the
$2^{-700}$ late determinant allowance. These terms and the preceding
losses fit $2^{-39}$ after multiplication by $251/250$.

## When to use the three-template price

Use that price for period one under the original
[nonvanishing modulo three condition](../fiveactive/sources.md#three-templates-when-the-period-is-one).
Two additional sufficient cases follow.

**Alternating scalars.** For $p=2$ and $P_0=1,P_1=-1$ the orbit
length is three. The earlier Gaussian-integer argument for a
nontrivial cube root applies to every orbit and would force period g.
A missing root at one implies that every orbit sum is zero over the
integers. We may use $|R_i|\le350$ throughout, by the preceding
exponential bound with $L=1,t=1/5$, at the same tail allowance in
place of the high test. Then digit 5 vanishes and digit 3 has magnitude
at most one. The orbit of digit 1 in column zero has the other two
slots at digits 5 and 3. Hence $|d_1(R_i)|\le1$ for every i.
On 32 chosen coordinates the free-parity comparison costs at most
$10^{-17}+(1.02\cdot3/8)^{32}<10^{-13}$. This gives the three
independent early templates on the retained mass.

**One nonzero column per period, $u\ge3$.** In either large field
at least one orbit has a nonzero projected entry, by shortness of
the digit slots and the low test above. Reading positions in steps
of g in that orbit, the support occupies at most three consecutive
positions cyclically. Its polynomial is a cyclic shift of a nonzero
quadratic or lower degree polynomial. Multiplication by it in the
length-m cyclic ring has rank at least $m-2\ge7$, since its gcd with
$Z^m-1$ has degree at most two. Thus the entire string has a cyclic
span of at least that dimension. The step 1,024 generates the same
translations, so the first six consecutive shifts in that order are
independent. A shorter dependence would give a recurrence spanning
the full orbit by fewer than six shifts. The earlier period-intersection
argument joins each such list to any ten late products.

In the [five-pair calculation](../fiveactive/moments.md#the-two-centered-pairs)
split the seven early blocks in order into groups of three, two and
two. For the nonnegative powered envelope apply Hölder with exponent
three to the three factors, giving each one the cube root of the
late factor. Each comparison then sees its own early group with
tripled powers and all ten late cells at the original power.
The early load is $3a\le3a+2b$ in that calculation's notation, so
one can use the larger independent-coordinate Hölder exponent padded
with constants. Taking the cube roots restores the original powers
and block counts, including the five late blocks. The single density
bound is unchanged. For the high-energy grouping, use the early
entries in consecutive layers of three joined to the ten late
entries in the first layer only. The final two early entries form a
pair when present. At a boundary keep the final early singleton and
the same separate dense E1 or row-60 allowance as before. Thus all
uses of the three-template price are justified without assuming a
period-three pattern in this case.
