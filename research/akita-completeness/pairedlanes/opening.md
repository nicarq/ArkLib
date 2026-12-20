# From linear observations to opening moments

Work on either block 12 or 13 of the [fixed experiment](README.md).
Put $q=2^{32}-99$, $F=\mathbb F_q$ and $S=F[Y]/(Y^{64}+1)$.
Write $P$ for [packing](../law/prefix.hpp#L32) and $e_t$ for the
[four trace directions](../excess/argument.md#charges-before-the-point),
$t=0,1,2,3$. The affine matrix stacks the four directions on
differences of cells. Use the [constant-column exclusion](../twoextension/opening.md#constant-columns-need-no-zero-slot)
and omit constant-zero columns in the upper comparison on a pass.
Restrict the independent reference to the active subset.

## The raw tests

Use the [covered digit columns and lane pairs](readings.md#which-readings-are-available).
For a frequency v on physical positions, $A_i(v)$ tests all four
directions on the recombined contribution of root row i. Stack the
tests for every covered column j and lane h. Write $R_i$ for row i's
raw mask. The necessary event is $\sum_i A_i(v) R_i=0$.

Indeed, a kernel frequency on the full affine matrix gives a scalar
constant across all cells for each t. Use the [fixed-frequency proof](../oneextension/opening.md#why-one-frequency-suffices)
through the Boolean step. Each early row supplies all eight digits of
each of four basis arrays. Recombining this constant would give its
multiple of $(1+16+\cdots+16^7)\sum e_t$ in the extension. A nonzero
multiple lies outside F, whereas every Boolean reading is in F.
If any prescribed Boolean reading is nonzero, choose one of them
before exposing the fresh E1 point. The degree-twelve estimate
with the union over q constants costs $12/q^3$ per frequency.
Otherwise each individual Boolean digit test vanishes. Recombining
the six digits at each covered j on an L0 pass gives the displayed
linear tests. The tests are necessary only on the pass. We price
their nonnegative indicators after dropping that restriction.

For each tuple of two through four positions first merge equal
positions and omit frequencies that vanish after merging. With
the [required coverage](README.md#a-comparison-for-varying-rows)
the [two-lane proof](readings.md#how-low-rank-forces-the-two-pairs)
gives rank at least two for every row map. It excludes only a
fixed set of quartets of formal weight below .002. The exclusion
does not apply to tests on just two or three distinct positions.
The maximum weight of a physical position is $1/112$, and that of
a group is $1/14$.

## Atoms for different rows

For prescribed linear tests of rank at least t on each row,
[average over the 1,024 maps](readings.md#different-root-rows).
Apply the [common-sum estimates](../oneextension/masks.md#atoms-of-prescribed-linear-observations)
to each map on its own independent t equations. In detail, with $C=.0256$ the two cases give
$$
       (C/2)^t+\Pr[\operatorname{Bin}(1024,.175)<t],
       \qquad C^t/\sqrt{65-t}.
$$
The same sixth-moment proof works at every $1\le t\le6$.
[The integer test](atoms_mean.py) checks atom bounds $p_t=1/k_t$
at $k_1=78,\ k_2=6100,\ k_3=469000,\ k_4=18000000$.
All uses follow a fixed choice of equations, before observing masks.

## Fourier charges

Use the [partial matching proof](../oneextension/opening.md#sorting-the-surviving-frequencies)
with the tuple of all raw masks in place of their common sum.
For the centered digit square f of one uniform field word the two
vectors of absolute Fourier coefficients are a and $a\otimes a$.
Active repeated positions use the same coordinate. Terms with all
merged frequencies zero agree exactly with the independent reference.
For other terms a split of the occurrences into two independent lists
gives a partial matching of frequency vectors. In degree two this
also covers parallel pairs. In degrees three and four charge a tuple
with all columns parallel separately below. A singleton outside the
span of the others contributes zero. All remaining tuples admit a
split of sizes 1 and 2 or at least two of the three splits of sizes
2 and 2.

For each fixed mask tuple maximize over the admissible matchings
satisfying the necessary equations. In degree four average over
the available splits before maximizing as in the cited proof. Each
matrix has row and column sums at most one. After averaging masks
an entry costs at most $p_2$ in degrees two and three, and at most
$3p_2/2$ in degree four. These bounds use fixed-frequency equations
and remain valid for a data-dependent active set.

Use the [sorted matrix bound](../oneextension/spectrum.md) with
$k=6100$ on every nonexceptional tuple. The digit-specific charges
in degrees two through four are
$$
 N_k(a)^2,\qquad N_k(a)N_k(a\otimes a),\qquad
 N_{\lfloor2k/3\rfloor}(a\otimes a)^2 .
$$
[The replay](atoms_mean.log) gives upper bounds in thousandths and
checks the old rank-two figures. It also gives $k=469000$ if a
fixed portion of the tuples has rank at least three for every
eligible frequency on every row. Apply the corresponding bound
separately to that portion. Charging the full rank-two price already
suffices. The return to the original square minus $43/2$ costs
.001, .03 and 2 in these three powers as in the same proof.

## Parallel readings

For three or four occurrences with at least two distinct active
positions, suppose all columns are parallel. The [short proportionality proof](../oneextension/opening.md#parallel-active-columns)
gives the same ratios on all individual Boolean readings in every
direction, outside the separately paid point loss
$6\cdot120^2\cdot12/q^3$ per tuple. For each pair, either both
entries in a reading vanish or both are nonzero. The largest absolute
Boolean entry is 16 from four taps in $[-4,3]$. One nonzero pair
thus specifies one of 318 ratios after common scaling.
If all readings on this pair vanish, any fixed ratio works.
Every chosen ratio enforces the two-position test on recombination.
The union costs at most $b=318p_2<.053$.

For the refinements use [the packed matrices](../fewlanes/moments.md#counting-the-incidence).
At one group there are four coordinates from each source side.
For U take rows $e_0,e_2$ on even orientations and $e_1,e_1+e_3$
on odd orientations. For V interchange the two parities. Each
chosen pair of rows uses its indicated side alone. The four rows
for any two distinct orientations at the same group have rank four
on that side. [The checks](atoms_mean.py) cover both tables.
On different groups the input entries are disjoint. Thus on a set
of distinct positions with at most two per group the selected two
rows per position are independent on either source side. This
remains true after multiplying by any nonzero lane at the chosen
column, since it is a unit.

Call a tuple marked if a physical position repeats or three entries
are in the same group. In degrees three and four the respective
weights are bounded by
$$
        m_3=3/112+1/14^2,\qquad m_4=6/112+4/14^2
$$
by the union bound. On an unmarked tuple a prescribed ratio within
one parity imposes two independent constraints on each row.
Two ratios on a triple of the same parity impose four. One ratio
on each of two disjoint pairs of like parity also imposes four,
using the two selected rows on each side. All four directions
are in the aggregate comparison. Therefore each input row may
use its own nonzero pair, or just its own nonzero side.

### Generally active rows

For two even orientations it suffices to test the invertible row
basis $e_0,e_2,(e_1+e_3)/2,(e_1-e_3)/2$. On such positions each
Boolean entry of this basis uses at most two integer taps by the
packing formula. It belongs to $[-8,8]$, giving just 86 possible
ratios. Write $a=86p_2$. On an unmarked same-parity triple, any
nonzero simultaneous reading of three positions gives at most
$32^3/2$ choices up to overall sign. All readings zero allow any
one choice. This costs $c=32^3p_4/2$. For two even and two odd
orientations use at most $86\cdot318$ ratio pairs, including
any all-zero readings as before.

In degree three, all orientations have the same parity with formal
weight $1/4$. Two even or two odd each have weight $3/8$. In degree
four take a triple of like parity if one exists, otherwise use both
pairs. Add the .002 allowance on exceptional quartets. The resulting
upper bounds for the two incidences are
$$
    b m_3+c/4+3(a+b)/8<.027,\qquad
    .002+b m_4+\max(c,86\cdot318p_4)<.008 .
$$
The single-pair fallback uses $b$ and $.002+b$ instead.

### Paired rows

Use only $e_0$ to identify ratios. If this reading is nonzero at any
covered location then at most 86 ratios are possible. If it always
vanishes, take its zero equations on recombination. For one position
this has rank at least one on every row because both source sides
are available. For two or three distinct positions of the same
parity the ranks are at least two or three. Indeed the four
$e_0$ rows of one parity in a group are independent on the
corresponding source side. Thus any pair costs at most
$86p_2+p_1<.027$, and any same-parity pair costs at most
$87p_2<.015$.

With at least three distinct positions one may choose a pair of
like parity. Fewer than three distinct positions force a collision
among the first three occurrences. Hence the cubic incidence is at
most $87p_2+(3/112)(.027-87p_2)<.015$. For quartics with at most
two distinct positions the seven partitions into two nonempty sets
give an upper weight $7/112^2$, including tuples with just one
position. Charge each part by equality to its first entry.

On an unmarked triple of like parity use the simultaneous $e_0$
reading and at most $16^3/2$ choices up to sign, or three zero
equations. On a split of two and two use the $86^2$ ratios or a
zero pair on either parity. Thus the quartic incidence including
exceptions is at most
$$
 .002+.015m_4+.012(7/112^2)+
 \max(16^3p_4/2+p_3,\ 86^2p_4+2p_2)<.004 .
$$

## Turning incidences into moments

On an active tuple every individual coordinate is uniform on the
affine reference. By Hölder its product of centered f values costs
at most 14,000 in the cube and 331,500 in the fourth power.
The independent reference is zero for a cube with at least two
distinct positions and nonnegative for every fourth product.
The same fourth-power cost therefore covers all exceptional quartets,
including nonparallel ones. Add these costs times their weighted
incidences to the full Fourier charges. The [price calculation](pricing.md)
uses the original raw mask mass on these upper bounds and pays
all point errors separately.
