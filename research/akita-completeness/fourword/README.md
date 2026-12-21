# Four readings at a time for every opening

**Every physical eight-position slice admits two groups of four.
Within each group the active readings have full column rank.**
[Physical.actual](pool/modules/ExactSplit.lean) covers arbitrary
1,024-vertex blocks over the scheduled field. Even one active row or
a dependence confined to the interior positions is allowed. There is
no lower bound on the starting rank. The partition can depend on the
block, and need not work for any other choice of four positions.

The [response calculation](../pooledcost/README.md) can therefore
price all eight digit planes of a block with four independent
comparison words instead of just one. This increases the sufficient
uniform energy threshold from 39,390 to **45,690** at
$V\ge480\cdot10^9$. It uses the same common opening point and
[73,231-byte schedule](../refs/schedule-catalog.tsv#L94).

The [remaining expectation](residual/README.md) has a test using
one raw history and the low and carried middle response digits.
Bounding its average over the original ideal law is still open.

## Why two groups suffice

Use [the physical readings](law.md) and let $W$ be the span of
the four field directions applied to all vertex differences.
A zero projection is fixed at its vertex-zero value. A set of
readings is free if the projection of $W$ onto its active positions
is surjective. Freeness is used only to detect frequencies.

Write $T=Y+Y^{-1}$ for $Y=X^{16}$ and $J=T^2-2$. The subspace
$W$ is [stable under $T$](pool/modules/Orbit.lean). On each of the
two parity sides, $J$ sends
$$
 (x_0,x_1,x_2,x_3)\longmapsto
 (x_1-x_3,x_0+x_2,x_1+x_3,x_2-x_0)
$$
and $J^2=2I$. [The field check](pool/modules/FieldValue.lean)
proves $q=4294967197$ is prime and two has no square root in
$\mathbb F_q$. Consequently $x,Jx$ are independent for nonzero $x$.
The [four-direction argument](pool/modules/OrbitBasis.lean)
gives $\dim W\ge4$ when $W\ne0$.

* If both parity projections are full, use those two sides.
* Otherwise [each projection has dimension at most two](pool/modules/TogetherSides.lean).
  A proper invariant side cannot have dimension three, since the
  induced map on the one-dimensional quotient would square to two.
  The turn interchanges the sides by invertible maps. The dimension
  bound forces $W$ to be the product of its projections, also true for
  the zero space.
* [On each side](pool/modules/PlanePair.lean), use the two opposite
  pairs when they are full. The action of $J$ takes the two opposite
  projections to invertible transforms of one another. If they are
  deficient, the adjacent pairs $(0,1)$ and $(2,3)$ are free on their
  active entries. Combine one pair from each side in each group.

[Two proof routes](pool/modules/Together.lean) reach this result.
The [other route](pool/modules/Inductive.lean) first gives three
as an upper bound. Since three does not divide eight,
[the group count](pool/modules/GroupSize.lean) reduces it to two.
[Referee.threshold](pool/modules/ExactSplit.lean) proves that
`Goal k` holds exactly when $k\ge2$.

For the lower bound, take an eight-position slice whose only
varying entry is $i=4$. Its readings at $i=3,5$ are active and
always equal on $W$. [The obstruction](pool/modules/Obstruction.lean)
proves they cannot be in the same free part. In the first one-row
capture, zero-based block 12 at residue 2 has only coordinate 66
potentially nonzero, with values 0 and $-3$ at vertices 0 and 32.
[Physical.physical_lower](pool/modules/ExactSplit.lean) verifies the
implication given those data. [The probe](probe.py) checks the data.
The result does not supply the arbitrary-four independence used in
some earlier moment comparisons.

## From physical energies to a product comparison

Fix the reached prefix and the prospective L2 masks. All thirty
blocks share the fresh point $\rho\in K^{10}$, where $K=\mathbb F_{q^4}$.
For word index $i$ put $w_i=2-1_{4\mid i}$. If $d_l$ is balanced
radix-16 digit $l$ of a word, the eight opening contributions in a
block are
$$
 U_l=\sum_{i=0}^{127} w_i d_l(E_i)^2,\qquad 0\le l<8 .
$$
Here $E_i$ is a physical scalar of the multilinear opening.
The weights sum to 224. At each residue $a<16$ color the positions
$a+16j$ by the split above. Give each of its two groups weight
$w_a/56$. These 32 weights sum to one and recover $U$ exactly as
the weighted mean of the group vectors $56\sum_{i\text{ in group}}d(E_i)^2$.
[Energy.block](pool/modules/Block.lean) proves Jensen's inequality
for any convex rational test on the eight coordinates, along with
the frequency condition for these same groups.

Take a group with $k\le4$ active words. Every nonzero frequency on
them sees a nonzero direction of a vertex difference by
[Frequency.detected](pool/modules/Frequency.lean). In the
[shared-point calculation](../excess/argument.md#the-shared-point)
this makes the character a nontrivial character of a nonconstant
multilinear polynomial over $K$. A Boolean edge changes its value.
Average first over the corresponding variable. The character
cancels unless a nonzero slope polynomial of degree at most nine
vanishes on the other coordinates. Thus the absolute bias is at most
$9/q^4$. This step uses the independent uniform point coordinates
of the ideal experiment.

By [Parseval](pool/modules/FourierVariation.lean) the sum of squared
differences from uniform is at most $(9/q^4)^2$. On $q^k$ outcomes
the total variation is at most $\epsilon=9/(2q^2)$. Inject the
uniform active words into their eight-digit strings. A nonnegative
test bounded by $M$ has expectation at most its uniform digit-grid
mean times $\eta=(2^{32}/q)^4$, plus $\epsilon M$.
[Price.test and Price.sizes](pool/modules/CharacterTest.lean)
prove this step given the character bound and injection.

Apply this grid comparison to the $k$ active words first. On the
[common good event](../pointcost/all_openings.md#joint-fee) each
fixed word has squared digits at most 16. An independent grid word
has mean square $43/2$ in every plane. By monotonicity and Jensen
one can fill each remaining position with such a word for an
increasing convex test. The resulting auxiliary vector has **eight
independent** entries with the common distribution
$$
 U_l^*=56\sum_{i=1}^4 d_{li}^2,\qquad
 d_{li}\ \text{uniform and independent on }\{-8,\ldots,7\}.
$$
This product law is used inside one block's upper bound. Neither
the actual words nor the blocks need to be independent.

Alternatively keep every prefix. Before Jensen replace each fixed
squared digit by its minimum with $43/2$ and add
$\sum_{i\ {\rm fixed}}w_i(d_l(E_i)^2-43/2)_+$ to that plane's base
energy. This is an exact shift of the physical total. Round it up if
using integer bases. The bound $M$ must include the shifted bases.
This option avoids the common exception charge.

## Price of a single mask draw

In column $j$ put $b_j$ equal to the sum of its six L2 response
energies, its actual T2 image energies and 224 for $80\le j<272$
only. This last term dominates the [binary cells](../reference/profiles.cpp#L164)
before averaging over the point. Use $U_j=0$ for $j\ge240$.
Let $C(e)$ be the original price with level
$\min(2850,\lceil e/50\rceil)$. The [guide](grid.py) uses knots
$G_0=0$, $G_1=C(50)$ and
$G_i=\max(C(50i),2G_{i-1}-G_{i-2})$ through 2850. Interpolate
linearly and extend the final slope. Then
$\widehat C(e)=G((e+49)/50)$ is increasing, convex and dominates
$C(e)$ at every nonnegative integer.

Set $a=3V/5$, $S=512\cdot10^9$, $N=\sum_{j\ge240}C(b_j)$.
Choose any thresholds with $\sum_B z_B=a-N$, before observing the
point. For each consecutive block $B$ of eight opening columns let
$$
 f_B(u)=\left(\sum_{j\in B}\widehat C(b_j+u_j)-z_B\right)_+,\qquad
 M_B=f_B(14336,\ldots,14336).
$$
On an enabled coefficient pass, subadditivity of the positive part
and the original cap give the following conditional estimate.
$$
 \mathbb E_{\rho}P \le Q =
 \min\left(S-a,\sum_B\left[\eta\,\mathbb E f_B(U^*)+\epsilon M_B\right]\right).
$$
Use zero on a disabled prefix or known coefficient rejection.
Other point-dependent stops can only reduce the nonnegative charge.
The thresholds may depend on the mask draw. The implementation
starts at the block means and distributes the remaining difference
in proportion to one plus the integer part of the standard deviation
in ticks, with 50 ticks per price unit.

[Mask.integrate](../pooledcost/pool/modules/MaskComparison.lean)
now gives, with the original multiplier $r=\gamma m(x_D)/g$,
$$
 \mathbb E[1_{R_2}D]\le
 2.525\cdot10^{-9}+
 \mathbb E[1_{R_2} r(\mathbb E_{\rm masks} Q-0.00148V)_+] .
$$
The first term covers at most $0.204$ parts per billion of selected
exceptional mass using the physical allowance floor. The inner
expectation uses the entire unselected mask law. In particular a
few cheap masks cannot establish that the inner charge is zero.

## Exact calculation and tests

For each reference price on the digit grid, [grid.py](grid.py)
rounds to adjacent bins with weights preserving its mean. The
conditional Jensen inequality bounds the positive part upwards.
The distribution of the sum below the threshold suffices, since
$\mathbb E(X-z)_+=\mathbb E X-z+\mathbb E(z-X)_+$.
The low coefficients are multiplied as packed integers with radix
larger than the full mass. Truncating above the threshold cannot
move any nonnegative index into a lower bin. [A second calculation](independent.py)
checks the upper tail directly. [Small exact cases](verify_grid.log)
also test rounding, missing rows and single-number edits.

For a prefix with $V\ge v$ and a mask with **all** bases at most $H$,
replace every base by $H$ and $V$ by $v$. This upper comparison
uses the same threshold in all thirty blocks. The
[192-bin calculation](thresholds.log) checks the following sufficient
values, including failure of this estimator at the next integer.

| Lower bound $v$ | One-word $H$ | Four-word $H$ | Gain |
|---:|---:|---:|---:|
| 7,726,610,880 | 21,524 | 28,280 | 6,756 |
| 400,000,000,000 | 38,345 | 44,697 | 6,352 |
| 480,000,000,000 | 39,390 | 45,690 | 6,300 |
| 510,000,000,000 | 39,744 | 46,022 | 6,278 |

A lower $H$ can pay for masks outside the comparison. If the cost
on the light masks is at most $kV$, the others cost at most
$S-3V/5$. For $0\le k\le0.00148$ and positive denominator it
suffices for the latter probability to be at most
$(0.00148-k)v/[S-(3/5+k)v]$. The [tail table](tails.log) and
[Lean rates](../pooledcost/pool/modules/MaskRate.lean) give two examples.

| $v$ | $H$ | $10^9 k$ | Allowed tail in billionths |
|---:|---:|---:|---:|
| 7,726,610,880 | 27,000 | 10,553 | 22,378 |
| 480,000,000,000 | 44,000 | 145 | 3,171,118 |

Run `bash check.sh --kernel` here. The [shared judge](../leanpool/README.md)
checks the locked theorem and the two proof routes. The physical
and probabilistic connections described above are written arguments.

* On three fresh histories with 1, 9 and 48 rows,
  [Lean replay](lean.log) agrees on all 46,080 entries of 1,440
  projected rows. [The probe](probe.log) also enumerates every
  single difference over $\mathbb F_3$. Eleven captured slices
  need two groups.
* On three further prefixes with 6, 17 and 56 rows the 544, 96 and
  0 fixed words were all zero. [The twelve mask comparisons](quotes.log)
  give $\lceil10^9 Q/V\rceil=1$ in every case. The one-word estimates
  ranged from 10,025,457 to 12,891,060 in the same units.
  [The trace checks](trace.log) verify the shared inputs.
  These are conditional calculations on named draws.
* The [residual calculation](residual/README.md) integrates the high
  pair and isolates one sufficient average. Its size on the full
  raw law is unknown.
