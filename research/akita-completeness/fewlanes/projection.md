# A projection bound for the first two radix-eight digits

Use the [raw L0 masks](../refs/stream.rs) before selection and the 64-coordinate
sum R of 1,024 independent masks in [the common mask calculation](../fiveactive/sources.md#the-common-mask-sum).
Put $G=\mathbb Z/64$, $H=\{x\in G^{64}:\sum x_i=0\bmod 2\}$,
$\rho=51/50$ and $\delta=10^{-17}$. All coordinate choices and linear
maps here are fixed before sampling R. The two low balanced digits of a
word are in bijection with its residue modulo 64.

## The comparison

Let $M:G^{64}\to G^m$, $1\le m\le32$, be an integer matrix.

* If $M(H)=G^m$, any set A of residues has
  $\Pr[MR\in A]\le\delta+\rho^m |A|/64^m$.
* If $M(H)\supseteq 2G^m$, any A has
  $\Pr[MR\in A]\le\delta+\rho^m\max_c |A\cap(c+2G^m)|/32^m$.

The second assertion concerns the maximum fraction on a parity class.
It requires no pointwise conditional bound on a rare support or parity.
The error is per **set** A. In applications we count a union of all
admissible tuples of digit values first.

### A choice of pivots and exchanges

Let d be the rank of M modulo two. By invertible row operations over G
make the first d rows independent modulo two and the rest even.
Write N for the resulting matrix after dividing the last $m-d$ rows by
two. For those rows any lift of the divided entries modulo 32 suffices.
Then N has full row rank modulo two. Indeed $M(H)\supseteq2G^m$
shows that $N(H)$ modulo two contains all vectors supported in the last
$m-d$ positions. Projection to the first d positions has rank d on the
whole domain.

Choose m columns of N independent modulo two, called pivots. Choose a
reference column outside them. The differences between all columns and
the reference span $N(H)$ modulo two. Take a basis of these differences.
Each involves a different nonreference coordinate. In particular a
pivot occurs in at most one of them.

One raw mask has an independent sign on each of the 31 units and ten
twos. The two support ranks are colexicographic, with the unit rank
varying first over the initial $2^{87}$ combined ranks. For a given
pair of coordinates seek a row permitting a swap of a unit and a zero.
Use either orientation, 30 further units outside the pair, and put the
ten twos in the first 30 remaining places outside the pair. In either
orientation each such position is among the first 31 places after the
unit choice. Since
$$
  \binom{31}{10}\le \left\lfloor 2^{87}/\binom{64}{31}\right\rfloor ,
$$
both support ranks occur. The probability of such a row is
$2\binom{62}{30}\binom{30}{10}/2^{87}>.175$ at every pair. Its
orientation is a fair bit.

Read the 1,024 masks in order, using the first such row for each basis
difference in turn. Failure is bounded by the lower binomial tail for
fewer than 32 successes of probability .175. This follows by exposing
one row at a time with the current pair determined by previous rows.
Reveal all magnitudes except the chosen orientations. Success indices
and all other revealed information are invariant under independent
swaps of the chosen rows. Thus the remaining bits are independent, and
$NR\bmod2$ is uniform on a translate of $N(H)\bmod2$. The conditional
law given a parity of MR is uniform over the $2^{m-d}$ possibilities
for the final coordinates of $NR\bmod2$. In the first assertion of the
comparison $d=m$ and all MR parities are equally likely.

### Signs with a fixed parity

At a pivot keep the signs outside its possible exchange row. Write a,b
for the numbers of remaining units and twos there. With a positive,
Fourier inversion on G bounds each atom of the signed sum by
$C(a,b)/32$, where
$$
 C(a,b)=1+2\sum_{j=1}^{15}
         |\cos(\pi j/32)|^a |\cos(\pi j/16)|^b .
$$
The two parity frequencies give the initial one, and the frequencies
at a quarter turn vanish. The sign sets of different pivots are
disjoint. After choosing orientations fix all nonpivot signs and all
exchange signs. For a prescribed output of M, the first d transformed
rows prescribe the corresponding N values modulo 64. The last $m-d$
prescribe them modulo 32. The pivot minor is invertible modulo 64.
Thus at most $2^{m-d}$ pivot residues work, giving a factor of at most
$2^{m-d}\prod_i C(a_i,b_i)/32^m$. The prescribed output also prescribes
$NR\bmod2$, which costs the reciprocal factor $2^{d-m}$ on its MR
parity class. The product of the C bounds is invariant under orientation.
Summing over output residues proves the two counting comparisons up to
the support average and failure probability.

### Averaging over the supports

The marginal probabilities at each coordinate are at least .484 for a
unit and .133 for a two. For units use the complete ranks as in the
[earlier calculation](../fiveactive/sources.md#the-common-mask-sum).
For twos let $B=\lfloor2^{87}/\binom{64}{31}\rfloor$. If the
zero-based coordinate is j and x earlier places are units, its index
among free positions is $j-x$ when it is free. A lower bound on the
two probability is
$$
 \frac1{2^{87}}\sum_{x=0}^{31}
   \binom jx\binom{63-j}{31-x} n(33,10,B,j-x),
$$
where $n(u,v,L,k)$ counts the first L colex v-subsets of u places
containing k. [mask_law.py](mask_law.py) evaluates it by splitting on
the largest position. It checks all 64 marginals.

An exchange removes at most one unit and no two from a pivot.
Charge $a_i<300$ at any pivot and exchange failure to $\delta$.
These events are invariant on the revealed orbits. On success, the
product of the C bounds has unnormalized mean at most $\rho^m$
by Hölder with exponent 32 and the constant one in the unused factors.
Here is the marginal check. At $u=300,305,\ldots,495$ put
$v=\max(0,133-\lfloor4(495-u)/5\rfloor)$. The probability on the
good branch that the upper bound $C(u,v)^{32}$ fails is at most
$$
  \Pr[\operatorname{Bin}(1024,.484)<u+1]
   +\Pr[\operatorname{Bin}(1024,.133)<v] .
$$
Start at $C(300,0)^{32}$ and charge each successive decrease at the
corresponding failure probability, adding the final value. The exact
upper sum is below 1.790018, which is below $\rho^{32}$. The script
folds the cosine arguments into the first quadrant, uses $3.141<\pi$
and $1-x^2/2+x^4/24$ as an upper bound, and rounds upward.

## When one polynomial gives the comparison

For any $U\in\mathbb Z[Y]/(Y^{64}+1)$ with an odd coefficient,
the projection of $UR$ to **any** chosen m positions satisfies the
second condition. To see this, put $t=Y+1$. Over G the relation has
the form $t^{64}=2W$ with W a unit. Indeed all intermediate binomial
coefficients are even and the constant term of W is odd. The reduction
modulo two is the truncated polynomial ring with $t^{64}=0$ and every
element with odd constant term is a unit by a finite geometric series.
If $U=t^a U_0+2V$ with $a<64$ and $U_0$ a unit, then
$$
             U=t^a(U_0+t^{64-a}W^{-1}V).
$$
The parenthesis is a unit. The complementary multiplier
$t^{64-a}W^{-1}(U_0+t^{64-a}W^{-1}V)^{-1}$ gives product 2 and has
even coefficient sum. Its multiples belong to H. Projecting the output
therefore still covers $2G^m$.

If $U(1)$ is odd, multiplication by U is invertible over G and preserves
H. As $m<64$, projection from H is onto. This gives the first condition.
For more than one polynomial one can simply check the corresponding
image condition. The second condition means every doubled coordinate
vector can be obtained from the generators $e_i-e_0$ and $2e_0$ of H.
The first is equivalent to full row rank modulo two on those generators.
