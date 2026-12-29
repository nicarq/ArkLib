# Restrict the witnesses to equation (8)

Use the original law P from [the entropy test](entropy.md#a-single-entropy-test-after-allowing-refinement).
Fix f, r and the same coverage predicate as in equation (1).
For a history d let p(d) be zero on failure of any of the three fresh
trials or on coverage. Otherwise use the exact price (1−40U)₊, with
U the mean over the first six L3 masks of the positive part of one
minus the expected overflow count over the last six. Put B = 2.45 · 2⁻¹³⁶.

## The pointwise restriction

Equation (8) holds precisely when **no** function w satisfies

    w ≥ 0,   E_P w = 1,   B w(d) ≤ p(d) for every d.           (9)

Indeed any such w makes log(w/p) at most −log B on its support.
Conversely if J = E_P p ≥ B, the density p/J fits (9), including
at equality. If J < B, choose a positive t strictly between J and B.
The finite entropy inequality at t proves (8) even for densities
that do not satisfy the pointwise bound. The zero-price case needs
no division. Thus there is no loss in looking only for a density
with the pointwise bound when testing failure of (8).

In particular, every event R of prior probability at most ε carries
at most ε/B of *any* such witness. This holds even if further
observations make R certain. It is stronger than a bound using
relative entropy alone. A law mixing 99% of P conditioned on an
event of mass 2⁻¹³⁶ with 1% of P costs at most 134.64 bits by
convexity, but its mass there exceeds the permitted 1/2.45.

Use ε = 2⁻¹⁶⁰. It now suffices to exclude

    w ≥ 0,   E_P w = 1,   (B−ε) w ≤ p 1{outside R}.            (10)

In fact if (9) holds, restrict w to the complement and divide by its
remaining mass, at least (B−ε)/B. This costs a relative reserve below
2.44 · 10⁻⁸. One must use the reduced budget in (10). The converse
with this fixed reserve is not asserted.

[Scoped Lean check](EntropyScope.lean.in) under the finite History law

* `equation_eight_iff` proves the exact equivalence with exclusion of (9).
* `equation_eight_of_core` proves (8) from the prior bound on R and
  exclusion of (10). Neither conditional rank nor a conditional
  exception allowance is a hypothesis.
* `equation_four_of_eight` produces eligible credits on the identity
  refinement and the original earlier budget from (8), using
  `equation_four_of_exact_lt`. The downstream transfer still uses
  `equation_two_of_entropy` with `equation_four_iff_entropy`,
  `equation_one_remainder`, `response_of_exact` and `challenge_of_response`
  with their existing coverage and later-stage hypotheses.

These reductions eliminate unrestricted searches over tilts and
separate tests on every child of an arbitrary refinement. A proof
still needs a prior estimate for the chosen R and exclusion of (10).
No field of Retained.Estimates has been discharged.

## A joint exposure under the original law

Here is a written estimate for R, for **every** fixed request. Use
[the stock layout](../StockSource.lean), [foldParts](../StockFold.lean)
and [the field decomposition and row geometry](../universal/grouped.md).
Fix the points and all three fresh attempts before the common tape.
A failed root can be skipped. All subsequent readings in this argument
are defined on the whole tape, extending the folds past failures with
the proposed masks. Drop pass and coverage indicators only in upper
bounds for nonnegative integrals. This uses the proposal experiment
of Overflow.outcome, before any first-passing amplification.

Write Y(r,b) for the 128-word T₂ product from X₂ row r and band b,
0 ≤ b < 10. The rows 12 and 13 are fixed before setup. For each
r = 16,…,22 separately take the linear readings z of the entire
raw row before radix expansion. Its 16,384 words come from the second
half of T₁[4+8(r−16)], seven full products and the first half of
T₁[12+8(r−16)]. All those multipliers are fixed. Its rank d is zero
or at least 1024 by the short unit argument. At d = 0 the raw row
and all its products vanish identically.

**Additional retained data.** Choose one of 64 packets of response
columns. For k = 0,16,…,496 and a = 0,1 this means

    k + a + 2i + m,    0 ≤ i < 8,    m = 0 or 512.

Retain all raw readings from T₁[0..64] contributing to these sixteen
columns, plus **both** opening-row products Y(12,b), Y(13,b) for all b.
These suffice for the full contribution of the fixed T₁ sources to
those L₂ responses, at the original proposed masks. Other contributions
can still depend on everything. The layout starts at cell 15808,
with width 256 and eight planes. Each participating block of eight
cells takes 128 readings. After removing row r which is already
retained, 14 or 15 such blocks remain. This checks both sides of
the wrap and accounts for the partial rows 15 and 23.

Conditional on these readings and z, the ten Y(r,b) are jointly
uniform on all but a set of affine leaves of total prior mass below
2⁻²⁶⁸, taking the union over all r of positive rank and all 64 packets.
Uniformity is asserted separately for each comparison on its own good
leaves. Intersecting all good events and then asserting independence
would be unjustified.

To prove it, on a fixed leaf the tape is uniform affine. Failure of
surjectivity yields a nonzero functional on the ten products in the
dual span of the observations. Restrict to one band and field sign
where this functional has nonzero coefficient λ. Under the trace
pairing, λ times the sign projection of the packed row then belongs
to a fixed scalar space of dimension at most

    d + 15 · 128 + 2 · 64 = d + 2048.

Indeed each fixed opening product uses just that band and contributes
at most 64 scalar dimensions on that sign. No rank additivity is
required. For fixed λ, pivot coordinates determine the projected
row and hence all z. On one sign a coefficient a ± ιb determines
both short integers by the sum-of-squares argument. The exact
alphabet here matters. In Stock.pack slots with j = 0 or 2 have
at most 256 possible pairs. At j = 1 or 3 the pair has a sum in
[−16,14] and a difference in [−15,15], at most **961** values.
Use the original uniform law of z before conditioning, then sum over
bands, signs and λ. The union costs at most

    64 · 7 · 20 · q⁶⁴ · 961^(d+2048) / qᵈ

using the worst d = 1024 since 961 < q. The previous 33² alphabet
would give a number above one with these retained readings.
At the other extreme this comparison can still pay for patterns
that become certain when the entire tape is revealed.

## A price using only the remaining cells

Use one group per r = 16,…,22, each containing the 80 packed image
cells of its ten products. Add each of the 20 opening products to
the unique group occupying its eight-column tile. In each group
the added products use distinct bands. Consequently the nonzero
fixed openings used in that group are jointly uniform *marginally*.
Integrate the raw products first on their good leaves. Drop the
good-leaf indicator before integrating these openings. The other
retained observations may be dependent, including the unused opening
in the same band. They need no uniformity assumption. In a group
the resulting upper comparison is the independent digit grid with
density at most ρ²⁵⁶⁰, ρ = 2³²/q. Structural zeros only lower
increasing tests. This last integration uses a fixed test of the
group, without adapting it to the opening values.

There are 304 columns with one charged cell, 160 with a raw and an
opening cell in the same group and 48 with raw cells from **two**
groups. The latter two scores stay separate. Let n = 1 or 2 be the
number of charged cells in one group in one column. On the full
grid their total energy E has the law of 32n independent digit
squares plus twice 96n more, each digit uniform in [−8,7]. Write

    Tₙ(e) = Pr_grid[E ≥ e],    gₙ(e) = floor(−6 log₂ Tₙ(e)).

For each group let S be the sum of its 80 scores gₙ at the observed
energies. On the grid E[2^(gₙ(E)/8)] ≤ 4. Indeed for an atom with
inclusive and exclusive tail a and b, its contribution is at most
(a−b)a^(−3/4) ≤ 4(a^(1/4)−b^(1/4)). Sum and telescope.
The grid product over the 80 columns is legitimate because all
eight planes of a full radix grid word are independent. Replacing
field words by the grid costs the density once per field word.

Take R to include the bad leaves above and any group S > 2688.
Use Markov separately within each group at 2688/8 = 336 bits.
Thus **P(R) ≤ 2⁻²⁶⁸ + 7ρ²⁵⁶⁰ · 2⁻¹⁷⁶ < 2⁻¹⁶⁰**.
This prior estimate removes the forced event of [the affine
refinements](entropy.md) at every rank, including zero. Even without
the other cells, its row 19 and 20 scores are at least 172032 and
258048. It also removes any single maximum-energy cell scored
individually, since g₁(14336) = 3072. No multiplication of
probabilities across groups or cost per later refinement is used.

### Deterministic transfer

Let Hⱼ be the actual energy of everything in column j **except**
the cells from these 90 products. It includes the other 210 products,
the response, openings outside the image section and actual bits.
Let Vⱼ be the [direct table](../l3/rotation.md) in integer numerator
units, indexed by ceiling energy divided by 50. Use direct12 for
j < 80 and direct11 elsewhere, extended by saturation D = 512 · 10⁹.
For a single group define b(i) = gₙ(max(0,50i−49)) for all feasible
rounded indices. For two groups use the minimum of b₁(i₁)+b₁(i₂)
over i₁+i₂=i, rounding the two energies separately.

For each tested nonnegative integer rate t put c = 125000t and compute

    A(H) = min_t [7 · 2688 c + ∑ⱼ maxᵢ
                    { Vⱼ(ceil(Hⱼ/50)+i) − c bⱼ(i) }].

Outside R this dominates the sum of the direct prices. Use the
actual rounded indices inside each maximum, monotonicity of Vⱼ and
the lower bounds b on the actual scores. The rate is chosen after
seeing H, since every rate uses the same score event. This argument
allows arbitrary dependence of H on the removed cells. The rates
in the checker are a finite search, without a claim of optimality.

On an unsaturated sum the direct calculation bounds the mean count
before truncation. A single saturated term already pays D. Therefore
Overflow.grouped_bounds gives grouped halves x ≤ min(1,A(H)/D).
In (10) it suffices to exclude densities using the larger price

    1{passing, uncovered} · min(1, max(0, 40 A(H)/D − 39)).     (11)

Thus no density in (10) can be supported where A(H) ≤ 499200000000.
The implication is one-way. The energy comparison can be loose
even on fully reachable histories. A bound on the mean of (11)
strictly below B−ε would suffice. The actual price in (10) can
still be used wherever stronger.

### Checks and limitations

[The checker](joint_entropy.py) uses integer tail counts from
[the square recurrence](shift_budget.md), cross-checks small counts
by enumeration, and checks all score bin inequalities, tile
assignments, rank arithmetic and density costs. For a uniform
residual ceiling of 48500 on one-cell columns and 43700 on two-cell
columns it gives 496362288304. Raising both by 50 gives 500606663296.
This brackets this particular sufficient test on that mesh only.
These ceilings are **not** assumed in the theorem.

| Existing fold replay | Largest S | Full direct numerator | A(H) |
|---|---:|---:|---:|
| Dense | 2127 | 285667130122 | 1065468007551 |
| Dense with forced images | 269592 | 19495254273627 | 12738305371970 |
| Shift | 92 | 168949851 | 9725654243 |
| Shift with 34-column target | 43256 | 945110433702 | 549081417029 |
| Block 315 | 811 | 25130889895 | 108990027833 |

The two lifted examples exceed the score cutoff. On those rows
A(H) is shown only as a diagnostic. The unmodified dense example
passes the score test and its direct numerator already implies
zero deficit, yet (11) charges one. Passing the score check alone
does not certify the affine leaf. These are individual replays,
with no inference about their frequency. The prior bound and the
table comparison are written deductions with exact numerical checks,
separate from the Lean implications above.

## Removing the other image readings on affine leaves

Expose through X₂ on the shared tape by retaining the setup readings
at each earlier fold, including the quantities needed for suffix
construction. Conditional on the previous readings the next linear
map is fixed. Retain the unrounded field values, before digit
decomposition. The earlier multipliers, pass flags, proposed masks
and points are then fixed on a uniform affine leaf. As in
[the earlier conditional comparison](shift_budget.md#a-computable-sufficient-test-on-any-earlier-part),
T₂ is now affine. One may reveal additional affine readings, paying
their actual prior law. Do not first restrict this law to the good
score event. Coverage and all such events can be intersected **after**
taking the conditional upper bound on exceptional mass.

Fix a partition of the nonconstant scalar image readings on this
leaf into c sets, each linearly independent on the translation space.
The partition may depend on the maps and offsets on the leaf.
It may not depend on the remaining tape. Singleton sets always work.
Put constant readings into the known energy exactly, using the
weights 1 and 2 before packing. In particular if the rank is zero
there are no random scores and all energies are known. There is
no density loss on constants.

For each set and each physical column it touches, compute one g
from the appropriate independent grid law. Use the tail counts of
a single-weight and b double-weight squares for the selected words
in that column. Denote by mᵢ the number of columns touched by set i
and by Sᵢ its sum of scores. Let m = ∑ mᵢ. The grid argument gives

    E[2^(Sᵢ/8−2mᵢ) | leaf] ≤ ρ³⁸⁴⁰⁰.

By the arithmetic-geometric mean inequality, for c > 0,

    Pr[∑ Sᵢ > 8(2m+176c) | leaf] ≤ ρ³⁸⁴⁰⁰ 2⁻¹⁷⁶.

Indeed the exponential of the average log score is at most the
average of these c nonnegative variables. This charges dependence
through c. It requires no independence between sets. For c = 0
the strict event is empty. Average over leaves **without** a
factor for their number. This removes the requirement to have a
large projected rank on every tile. The cost can still be large
where there are many repeated readings.

As before take the minimum sum of score bounds for each total rounded
index. Add the new score allowance to the prior allowance only for
a comparison which uses both. H now consists of the response,
non-image opening, bits (bounded by 224 where present), and exact
constant charges. Three simultaneous comparisons cost in total

    2⁻²⁶⁸ + (7ρ²⁵⁶⁰ + 3ρ³⁸⁴⁰⁰)2⁻¹⁷⁶ < 2⁻¹⁶⁰.

The comparisons below preselect partitions on each leaf and take
the best resulting bound. One can also optimize a partition from
the known maps and H before sampling. There is no free search
over partitions after reading the unknown images.

[Integer checker](joint_projection.py) with three layouts and the
same numerator threshold 499200000000. Entries give the largest
uniform ceiling for H accepted on the 50-unit mesh using the tested
rates. These rows use no constants. Counts are conditional on the
specified independence within sets.

| Number c of independent sets | Whole tiles | Two equal halves | Prior 90 plus remaining tiles |
|---:|---:|---:|---:|
| 1 | 30250 | — | 28800 |
| 2 | 30100 | 29700 | 28650 |
| 4 | 29800 | 29450 | 28300 |
| 8 | 29300 | 28900 | 27650 |
| 16 | 28150 | 27650 | 27050 |
| 32 | 26200 | 25350 | 24800 |
| 64 | 21500 | 21400 | 19550 |

Whole tiles place all readings of each tile together, so m = 512.
The last column does the same for just the 210 remaining products
and adds the prior costs of the 90. The middle column splits each
tile in two, each with half of each weight and in distinct sets,
so m = 1024. This applies even when the two halves repeat each
other exactly and the joint rank is halved, provided each set
separately has independent readings. That example is a statement
about affine laws. No assertion of reachability is needed. The
checker also enumerates all 81 two-dimensional linear maps over
the three-element field with a fixed translation, including rank
zero and a repeated reading for which multiplying the probabilities
gives 1/9 in place of 1/3.

For the full-rank affine slices verified by the two right inverses,
use each replay's actual proposed L₂ mask, zero endpoint and bit
allowance. The dense caps have maximum 63870 and rounded-up mean
44305. Whole and split numerators are 15948697088000 and
16195232801128. The shift caps have maximum 15034 and rounded-up
mean 9753. The numerators are 26323648646 and 68347237264.
The latter profile fits even before revealing any of the images.
The prior probability of the problematic response profiles is
still essential, even at maximum image rank.

In [Lean](EntropyScope.lean.in), `tail_score` proves the telescoping
bound with x the fourth root of the inclusive tail and s the score
factor, assuming x³s ≤ 1 at each atom. `equation_eight_of_profile`
uses the original price and proves (8) from the prior exception
bound, the unsaturated count comparison or saturation, and the
strict mean bound for (11). It does not assume the count is
bounded by a saturated price. The derivation of the affine and
grid hypotheses and the table arithmetic remain outside Lean.

## What can already be paid before the response is known

This comparison concerns the remaining H in (11). The dense example
shows the need to price the response under the earlier law. Use
[the 128-word marginal lemma](../universal/marginal.md) for each
T₁[t], 0 ≤ t < 109. There is no comparison here for t = 109.
The union of its prior exceptional leaves costs less than 2⁻³²⁰.
At a structural zero skip the test. Otherwise one packet of
128 field words has the full grid upper comparison at cost ρ¹²⁸.
The 1744 packets use the eight cells at start + a + 2i, 0 ≤ i < 8,
a = 0,1 and start = 15808,15824,…,15808+109·128−16. All eight
use one L₂ mask. This is a union of comparisons, with no product
of probabilities across packets.

For each nonzero packet take the sum of g₁ on its eight source
cell energies. A sum above 1600 costs at most ρ¹²⁸ · 2⁻¹⁸⁴
by the same fourth-root estimate. This test already excludes
the dense earlier slice regardless of its L₂ proposal.

There is also a bound on the **actual low response** allowing an
arbitrary dependent contribution from all other rows. Write [v] for
the balanced residue in [−8,7]. For a packet let z be the contribution
of its source row after the proposed L₂ mask, and y the contribution
of all other rows. On a passing response the low digit is [z+y],
since the admission interval is exactly [−2184,1911] and
Stock.representative recovers it. Positions i divisible by four have
weight wᵢ = 1 and all others have weight 2, by Stock.pack. For eight
cells indexed by l put

    L = ∑ₗᵢ wᵢ [zₗᵢ+yₗᵢ]²,
    D₀ = ∑ₗ min_{a mod 16} ∑ᵢ wᵢ |[yₗᵢ−a]|.

L is the energy of those eight low response cells at X₃ cell
indices 3k, k the corresponding X₂ column. On the common good
event it satisfies all the bounds

    L ≤ min(114688, min_s (cutₛ − 1 + s D₀)).

| s | 4 | 8 | 10 | 12 | 14 |
|---|---:|---:|---:|---:|---:|
| cut | 95659 | 76628 | 68501 | 63382 | 61125 |
| k for base 1+1/k | 31 | 62 | 72 | 75 | 75 |

Proof. Each packed pair on the grid is (a+b,b−a) modulo 16.
It is uniform on pairs of equal parity with exactly two preimages.
Conditional on the packed parity vector all lifts are independent
uniform among their eight options. The same holds for the singles.
Every stock L₂ mask is invertible modulo 16 on the negacyclic
ring. Indeed 2⁹⁸ < binom(128,31), so the combinatorial decoder
selects 31 distinct taps. Modulo 2 the relation is (X+1)¹²⁸
and the mask evaluates to one at 1. An inverse lifts modulo 16
by the finite geometric series for a multiple of 2. Hence the
mask maps each parity coset bijectively to a parity coset.
Conditioning here is on the comparison grid, before returning
to the field law.

Define Fₛ(u) = maxₜ ([u+t]²−s|t|) for balanced t. Pointwise, for
any choice of offsets aₗ,

    L ≤ ∑ₗᵢ wᵢ Fₛ(zₗᵢ+aₗ) + s ∑ₗᵢ wᵢ |[yₗᵢ−aₗ]|.

For base b = 1+1/k define M(w) as the larger of the two parity
averages of b^(w Fₛ(u)). The integer checker verifies

    ρ¹²⁸ · 2³² · M(1)²⁵⁶ M(2)⁷⁶⁸ < b^cut / 2¹⁸⁴

and failure of the same comparison one unit lower. The 32 bits
pay for all offsets, so the minimizing offsets can be chosen
after observing the response. The probability for this test
per packet and slope is below 2⁻¹⁸⁴. Together with the source
energy test, add at most 2⁻³²⁰ + 1744 · 6ρ¹²⁸ · 2⁻¹⁸⁴ to
the previous prior charges, still strictly below ε. The actual
low response may be arbitrary on all-zero packets, which are
skipped. No conditional freshness of y is invoked.

[The response replay](joint_response.py) finds 242 nonzero
packets on each fixture. Dense has maximum source score 2142
and violates the transported low bound on 196 packets, with
maximum excess 42300. Shift has maximum upper score zero and
no violations, with largest excess −24719. These counts are
correlated. The argument charges a union, once, under P.

## Where marginal information provably stops

Consider a relaxation used **only** to test the residual profile
method. Give two source rows exact independent uniform field words
*within* each row. Keep independent stock L₂ proposals, independent
of both rows. Keep the packed low response calculation. Abstract
away the earlier relation between rows and set the pass and
uncovered indicators to one. Give the 240 opening cells the law
of thirty independent uniform field products, also independent
of the rows. Evaluate the three full-information ceilings above
with c = 1, 1 and 2 respectively. These are numerical functions of
the response and opening energies. The relaxed experiment does
not assert a realizable X₂, opening, rank pattern or uncovered
Akita history.

The following coupling defeats even the best of these three
ceilings in this relaxation. For each word of the first row,
apply a radix-digit involution v ↦ [C−v] to each of its eight
digits, where C = −8 on single positions and on the lower half,
and zero elsewhere. Thus, for each logical 128-vector, the packed
C has all entries 8 modulo 16. The field representatives omit
99 of the 2³² grid words. Retain every involution pair within the
field alphabet and fix a word if its partner is omitted. This is
a permutation, hence the second row has exactly the same product
law. With probability at least 1−16384 · 99/q there is no omitted
partner in the entire row. All other response contributions in
this comparison are zero.

The two independent 129-bit mask words agree with probability
2⁻¹²⁹. Each decoded mask has 31 taps by
[unrank_spec](../EarlyColex.lean) and 2⁹⁸ < binom(128,31).
Multiplying the all-eight vector modulo 16 by any such mask
leaves it unchanged. Negacyclic signs do not matter at residue
eight. The two rows together also stay inside the L₂ range by
2 · 31 · 16 = 992. All 1024 low cells have energy 14336, contributing
28672 to **every** L3 column since 3 is invertible modulo 512.

Let p₀ be the exact one-cell grid probability of energy below 3800.
All 240 opening cells have energy at least 3800 with probability
at least (1−8ρ¹²⁸p₀)³⁰ > .35. At the resulting lower vector H,
28672 plus 3800 in the first 240 columns, the three numerators
are 504356222784, 639289794240 and 556867713056. The best price
in (11) is above .4. All three functions are monotone, so even
ignoring middle and high energies, the relaxed mean of this price
exceeds **7B**. Removing another event of mass ε cannot fix this
gap. This result rules out inferring the required small mean of
this particular upper bound from these source marginals. It
says nothing adverse about the actual grouped price or protocol.

## What the true affine law buys, including a constant sum

Now work again in the original experiment. Before the fresh L₂
proposal, condition on the earlier affine exposure fixing X₁,
before reading T₁. For two raw packets at the same L₂ columns,
let X,Y be the 32 field words at the single positions in each.
The joint law is uniform affine. Let a be the larger of the two
individual ranks and t the rank of X+Y on this leaf. Neither is
assumed positive. The probability that all eight digit sums
are 8 modulo 16 on every one of these words is at most

    (256/q)^t · (9⁸/q)^max(0,a−t).                            (12)

Indeed the integer sums in any digit are −8 or 8, with nine
and seven choices of the first digit. The resulting 256 field
sums are distinct. Differences between integer sums of whole
words are multiples of 16 and strictly below 2q in magnitude,
so no two different integer sums coincide modulo q. Signed digit
expansions here are unique by considering the highest differing
digit. First expose the t independent field sums. On every
compatible fiber the larger-rank row has at least a−t independent
scalar readings remaining. Each has at most 9⁸ compatible values.
This proves (12), including the case of identically fixed sums.
At t = 0 and a = 32 it gives less than 2⁻²¹². At a = t = 0
use exact compatibility, which can cost one. No independent
resampling of X or Y occurs.

For the specific coherent pair mechanism above, multiply by the
independent proposal equality probability **before** applying
any pass flags. Union over at most binom(30,2) · 128 packet
pairs, including the raw last product when available. If t ≥ 2,
or t = 1 and a ≥ 5, or t = 0 and a ≥ 8, this costs less than
2⁻¹⁶¹ in total. When a = 32, even matching any twelve of the
32 words costs below 2⁻¹⁶⁵ including the same union. Apply
(12) on each twelve-word subset, where the projected larger
row has rank twelve. Both charges together with all previous
ones still fit ε. This is a bound on a specified pattern, **not**
a necessary condition for a high response.

[The prototype](joint_projection.py) also enumerates the
radix-four, q = 251 case. An exact field permutation matches
246 of 251 words, while the best affine line with the first
coordinate free matches 73. The sum takes 16 possible values.
The stock estimates use integer inequalities, independent of
this reduced experiment.

## Remaining unrestricted obligation

No field of Retained.Estimates is proved here. The exact goal is
still exclusion of (9). A sufficient, smaller problem is exclusion
of (10) with the union above. The residual price in (11) can now
be evaluated before unknown image readings, from true response
and opening profiles, the affine decomposition and any fixed
readings. On paths where that bound saturates, retain the smaller
exact grouped price if available.

I recommend bounding the joint law of the response and the
available image projections on the same earlier exposure. Use
(12)'s order of revealing sums and then surviving coordinates
for low-digit constraints, conditioning on the actual mask
relations and charging their frequencies. The missing bound is
for **all** ways several rows and the remaining digit planes
can produce a costly profile, including affine offsets that
leave very few independent coordinates. The marginal example
explains why separate source tails cannot close this step.
A proof may instead work directly with (10) where a profile
bound loses too much. No part of this reasoning changes the
retained history or downstream probability accounting.
