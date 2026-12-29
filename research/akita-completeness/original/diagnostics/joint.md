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
