# Joint cost of many L3 hits and a price miss

Use D, M and W in [(51)](band_rows.md). Set m = 1_D M and write
Rⱼ = Lⱼ + Bⱼ for the pair of low energies and the sum of both
middle and both high energies in the column. Here Lⱼ denotes
the **pair**. Below, L(t) denotes one low cell. Use the original
fresh prior of [Overflow.response_mean](../OverflowLaw.lean).
The tests below remove two contributions in [(45)](mask_bands.md).

* Let C be the [price test (56)](joint_masks.md) using the new
  allowance A below. This uses the actual upper digits, opening
  and images, including all their dependencies.
* Write a for any positive bound with 1024 a² ≥ 18816² A.
  If a < 6741, let S be the test

      ∑ⱼ (Bⱼ−9408)₊² ≤ 512 (6741−a)².

  Otherwise take S empty. This second test needs no condition
  on the opening, endpoint or image law.

For every request, including those with zero residual image rank,

    E m ≤ 2⁻¹⁴⁴ + E[1_{outside C} 1_{outside S or m<65556} m].   (65)

Thus the event in [(61)](joint_gate.md) inside S has mass below
2⁻¹⁶², even if (56) fails. Outside S a large count still needs
the earlier probability estimate. Smaller counts on actual price
misses have their original cost. Either exclusion can be combined
with the other estimates on the same prior by adding charges.
Nothing here changes the coverage predicate, (33), the first
accepted proposal, the challenge filter or the retained measure
used for later stages.

## Two lists with different ranks

Fix the input, query and passing root proposal before setup.
In each of the nine [groups](joint_masks.md) choose two disjoint
lists of mask rows, of combined length b from 4 to 8. Each row
must supply a T₁ product on the group. Each list needs its own
comparison with independent uniform big products. **The two
lists need no joint comparison with each other.**

One sufficient procedure uses [six columns](../universal/sixcolumns.md).
For each list take two distinct v in [65,109) whose X₁ row
contains a complete active native packet. In a group their gap
is a nonzero multiple of eight less than 44, hence nonzero
modulo eleven. Add up to two nonzero fixed X₁ rows with v < 65
in the group. If adding two, require their multipliers to be
linearly independent on each big sign. For one, the uniform
marginal follows from [short injectivity](../universal/marginal.md).
The two extra observations then have the required product law.
In particular **one early product per list** only needs two
nonzero early rows in total. Those rows may be identical.

Use one choice for each late pair before setup, including a
common choice for the two halves of the wrapping group. The
common exceptional mass for all comparisons is below 2⁻¹⁶⁸.
To have fewer than four eligible late products in one group
requires at least respectively 66,44,44,44,44,55,66,66,66
inactive native blocks in group order. Count the smallest
numbers of disjoint complete packets in the rows that must be
lost. Thus 981 active blocks suffice for b = 4 regardless of
native rank or early support. Other activities may also work.
Use the deterministic allowance one per cell in any group
lacking a comparison. If using different prior comparisons,
pay their common exception explicitly.

### Keeping the masks shared

Let n be the group size. Use g, Z, d and the shift by 8 from
[(55)](joint_masks.md). For clarity set

    Z(y) = ∑ᵢ wᵢ [(yᵢ−8)²−43/2−(−1)^yᵢ/2],     0 ≤ yᵢ < 16,
    μ = E_grid Z² = 157248,       U = ∑ₜ (Z(yₜ)²−μ).

On a real proposal y is the raw response plus 8 modulo 16.
Then Z(yₜ)² ≥ (L(t)−4928)₊². The grid in the definition of μ
consists of 128 independent uniform residues. The square sum of
the weights is 416. The unshifted function U has nonnegative
Fourier coefficients. Indeed g is an autocorrelation, and
multiplication preserves nonnegative spectrum. Subtracting μ
removes just the constant of Z². Equivalently, subtract the
uniform mean from each feature in the factored kernel. For
even k, Uᵏ is nonnegative, with nonnegative spectrum. The
translation on actual values changes phases only.

At a mode of Uᵏ, keep the earlier common good event and L₁
passage. The fresh L₂ masks are still independent by row. Take
absolute values of their characteristic functions, retaining the
two lists and dropping all other factors at cost one. Write X,Y
for the two products of moduli. By Cauchy on the **original**
earlier measure the absolute mode integral is at most

    √(E[1_good X²] E[1_good Y²]).

One may drop L₁ passage in each factor now. A T₁ product was
computed before the L₁ proposal. On a list of length r substitute
the joint radix grid at density ρ^(2048r) with ρ = 2³²/q.
No offset or passage conditional law is transferred to the grid.
The combined density is at most ρ⁸¹⁹².

Each squared modulus on a grid is the characteristic for the
difference of two independent proposals acting on that same
grid. Fix both masks first, keeping the difference common to
all n positions. Orthogonality on the grid gives one if the
mode annihilates the resulting subgroup, zero otherwise. Here
we use [the packing inclusion](../universal/valuation.md) of
π⁹⁶, π = X+1, in the ring modulo 16. Take Vᵢ to be the product
over the n cells of the ideal πⁱ. The following implications
hold for **each row**.

* If the mode is nontrivial on V₂₂₄, equal supports are necessary
  for a nonzero average. Otherwise the difference has valuation
  below 128 and the subgroup contains V₂₂₄. Equal supports have
  probability 2⁻⁹⁸.
* If it is nontrivial on V₃₅₂, equal masks are necessary. A
  difference of valuation at least 256 is divisible by four,
  hence zero for entries in {−2,…,2}. The cost is 2⁻¹²⁹.

These probabilities are exact for the truncated colex support and
independent signs in [Stock.laterMask](../StockSampler.lean).
Multiply inside each list and take the geometric mean. This is
why an odd total b can still be used.

### Integer comparison

Let mᵢ be the moment of Uᵏ at a uniform argument on Vᵢ.
It equals the sum of the coefficients on the annihilator.
Majorize the three successive frequency ranges by their
cumulative masses. For the final one use U(0)ᵏ. On the good
submeasure the expectation is at most

    ρ⁸¹⁹² [m₂₂₄ + 2^(−49b) m₃₅₂
             + 2^(−floor(129b/2)) (n(9408²−μ))ᵏ].             (66)

Use the [earlier moment routines](joint_masks.py) for the
uncentered moments. In V₂₂₄, each class of four sites modulo
32 shares a uniform choice of 0 or 2 modulo four and has
independent higher bits. In V₃₅₂ the choices are 0 or 4 modulo
eight. These follow by reducing π⁹⁶ modulo two. Center by the
binomial expansion of the shift by −nμ.

The table gives 100000 v and k for the two sizes. The
[integer check](joint_load.py) verifies that (66) is below

    2⁻¹⁶⁶ [n(9408² v−μ)]ᵏ,

with positive bracket. Thus ∑ₜ dₜ² ≤ n v outside the stated
exception on this group. In every entry, keeping the uncentered
moment bound with μ replaced by zero misses this same test for
every even k from 2 through 96. This checks one specific bound,
with no lower bound on the true tail.

| b | v scaled, n = 128 | k | v scaled, n = 64 | k | 1000 A | a | 6741−a |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 9463 | 26 | 10723 | 28 | 98514 | 5837 | 904 |
| 5 | 4333 | 34 | 5188 | 36 | 45465 | 3965 | 2776 |
| 6 | 2672 | 40 | 3317 | 44 | 28187 | 3122 | 3619 |
| 7 | 1899 | 48 | 2511 | 52 | 20230 | 2645 | 4096 |
| 8 | 1524 | 56 | 2096 | 60 | 16338 | 2377 | 4364 |

Use A ≥ ∑ n v, rounded upward. The last three columns take the
same b throughout. Different groups can have different choices.
For the price test in (56) the following uniform ceilings on
the separately rounded gⱼ+Bⱼ suffice. The chosen rate misses
at the next 50-unit step. The full profile test is preferable
when the offsets vary.

| b | Ceiling | u / 10⁶ | Left side |
|---:|---:|---:|---:|
| 4 | 38550 | 5711 | 496360574394 |
| 5 | 40600 | 7496 | 498966744921 |
| 6 | 41400 | 9409 | 495277990986 |
| 7 | 41900 | 11122 | 497209768883 |
| 8 | 42150 | 12295 | 495680356437 |

## How much energy do the ordered hits require?

This step is deterministic. Take any k directed hits among n
vertices, no loops, and nonnegative xᵢ with xᵢ+xⱼ ≥ 1 on each
hit. Let h vertices be high, meaning xᵢ ≥ 1/2, and l = n−h.
There are at most h(h−1) hits among them. No two low vertices
hit. At least c = ceil((k−h(h−1))₊/2) different unordered
high-low pairs hit. Discard a candidate h if c > hl.

Begin with a charge h/4. Give each high-low pair with values
x,y respectively the remaining charge

    (x²−1/4)/l + y²/h.

These charges sum to ∑ xᵢ² − h/4 when both parts are nonempty.
On a hit, Cauchy gives x²/l + y²/h ≥ 1/n. When h ≥ l also
use x²+y² ≥ 1/2 and x² ≥ 1/4. Consequently a lower bound for
∑ xᵢ² is the minimum over the remaining h of

    h/4 + c · (1/n − 1/(4l))     if h < l,
    h/4 + c / (4h)                if h ≥ l.

A zero c requires only the initial charge, also for an empty
part. One can use any k, including an actual count after the
graph optimization. No symmetry of the directed edges is needed.

For n = 512 put xⱼ = (Rⱼ−19264)₊ / 19774. The sum constraint
holds by 58302 = 2·19264 + 19774. At k = 65556 the minimum is
421833/7088 at h = 69. Thus the positive excess has RMS
greater than 6741. At 108335 and 232398 hits the corresponding
lower bounds are 7933 and 9598. To check tightness for this
information alone, take 69 excesses of 17104, 442 of 2670
and one zero. This gives 65688 possible hits with RMS below
6752. This is a test of the deterministic inequality alone.

For k = 65556 the Lean proof avoids minimization. Add the h
high diagonal pairs for the calculation only. The upper bound
2·512 h − h² on this augmented count forces h ≥ 69. At h ≥ 239
the initial charge suffices. Otherwise, even ignoring integer
rounding on c, the gap for the lower bound 59.51 after clearing
the denominator 4096 l is

    24832 + (h−69)(4(h−286)²+22256) − 4096 l / 100 > 0.

On the surviving submeasure from (66), the RMS of
(Lⱼ−9856)₊ is at most a by the two-cell square inequality
and the actual permutation of the low cells. The RMS triangle
inequality applied at anchors 9856 and 9408 proves the asserted
restriction on S. The price comparison (56) removes all counts
on C. The total omitted prior mass is at most
2⁻¹⁶⁸ + 9 · 2⁻¹⁶⁶ < 2⁻¹⁶². Multiplication by 512 · 511 gives
(65). This does not require two independent tail events.

## A rank-zero check where the previous price test fails

Use the [fixed earlier setup and points](residual_tape.py).
Reading T₀ reveals the first 640 big tape entries. Each group
has at least two early nonzero rows, checked via their nonzero
products. Their nonzero multipliers are fixed at the root, so
the list choices can use those multipliers before reading setup.
All native blocks are active. This gives b = 6, without a
rank test between the two earlier readings.

For a second proposal at this prefix, draw the thirty input
words by consecutive calls to getrandbits(129) in Python's
Random(69). This is a reproducible choice of a single proposal.
Keep the actual mask decoder. Its response lies in [−750,748].
The complete graph passes all 1168 arguments. The following
values use the actual Bⱼ. Only the direct sum uses the actual
low cells.

| Calculation | Price |
|---|---:|
| Direct sum | 75208853047 |
| (57) with 1000 A = 129792, lower bound at every rate | 499402896046 |
| (65) with 1000 A = 28187, upper bound at u = 6660 · 10⁶ | 191011502232 |

For the lower bound choose maximizing low energies separately
at rates 5412852477 and 5412852478. For each vector write p for
its price before penalties and d for 2000 times its sum of
squared positive excesses minus 129792 · 18816². The two lines
p − u d/(2000 · 18816²) bound (56) from below at all rates.
Their d have opposite signs. Mixing them to cancel d gives
660280857106185841009 / 1322140625, strictly above T.
These maximizing vectors need no joint realization by a mask.

The checker first recovers all 3072 original response energies
from the packed inputs using integer polynomial multiplication,
then substitutes the new proposal. It tests the counting
inequality on all rows over five levels in sizes two through
six. Run `python3 -I -B replay.py NEW_DIR --section band_pair
--section adjacent_products --section mask_moment`. The replay
illustrates slack in a sufficient price test. It says nothing
about the probability of this prefix or the size of D.

[The Lean checks](JointLoadScope.lean.in) prove the centered
kernel comparison in `centered_samples`, the frequency sum
given the two second-moment bounds in `load_moment`, the
directed count bound in `hit_load`, the energy implication in
`split_load` and the prior accounting in `load_debit`. The
application of the grid law, subgroup comparisons, physical
layout, larger counts and numerical thresholds are written
arguments with external checks.

The remaining expectation in (65) includes small counts when
the price test fails, and large counts with enough upper
energy. In particular even at b = 6 we still need information
on the middle digits together with the earlier price offsets.
No field of [Retained.Estimates](../RetainedBudget.lean) has
been discharged.
