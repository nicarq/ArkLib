# How expensive can the minimum graph be after the price test?

Keep the original direct certificate, the k = 0 one-group A,
the payment event D of [(50)](band_fit.md) and the minimum
ordered count M of [(51)](band_rows.md). Use zero off D for
m = 1_D M. Every solution of [(45)](mask_bands.md) with this
accounting must have, for every request,

    Pr[m ≥ 65556] ≤ 2⁻¹³⁸ / 65556 < 2⁻¹⁵⁴.                     (61)

Indeed on those histories every certified graph counts at
least that many enabled hits. Apply the lower bound in (49)
and Markov. This uses even the non-strict allowance and gives
it all to one range of counts. In the other direction it would
take more than a bound on this one range to prove (45).

There is a reachable observation O through X₂, with full
remaining image rank, and also refinements down to fixed
image values as specified below, on each of which

    65556/32 < E[m | O] + 65556 (Pr[E and covered | O]
                               + E[1_E q₀ | O]).                 (62)

E is a specific set of passing proposals and setup completions.
On E **both** price gates are missed. A complete graph is
feasible and even the cheapest graph counts at least 65556
directed hits. In particular (62) includes the original
coverage and residual choices. It rules out a uniform
conditional proof by paying for (45) and (33) on every
observation separately unless coverage absorbs the cost.

For example, suppose within O the covered parts have the
[unweighted direct-table guarantee](shift_budget.md) with
conditional expected clipped direct price, including their
indicators, at most 2⁻¹⁴⁰ in total. This applies when using
such comparisons on a partition **inside** O. Even the direct
price with one common rounding and no bit energy is at least
1/16 on E. Thus the coverage term inside parentheses is at
most 2⁻¹³⁶. If certifying wherever feasible, q₀ vanishes on E
and E[m | O] > 2048. A global coverage guarantee need not hold
inside O. The conclusion also need not apply to a different
price such as the exact grouped rejection comparison. Retain
(62) with the actual coverage term in those cases.

## Observations and a single mask word

Use the native input, query, first two proposals and first
later point of [the dense construction](dense.md). The first
two proposals pass. The linear observations there leave all
38400 L₂ image words jointly uniform. We use the following O.

* Take that whole affine slice, or refine it before the fresh
  L₂ masks with a joint uniform projection missing at most
  one word per eight-column image group. The unselected words
  may depend arbitrarily on the others. For example, fix one
  word in each group on this slice.
* Alternatively, fix all 300 image products to the particular
  target described below. This leaves zero image rank.

All L₂ points are allowed. The [checker](joint_gate.py)
bounds every response coefficient by 323 in absolute value
by summing the largest 31 absolute letters per contributing
row. All L₂ proposals therefore pass. The same X₂ has 601
positions t with row 25 constant −8 and other rows zero. As
in [(34)](mask_bias.md) write S for the row 25 sign sum, Pᵢ
for the sum through site i. Every such position has low energy
14336 and the same middle energy

    Z = ∑ᵢ wᵢ [(S+1)/2 − Pᵢ]²,

where brackets mean balanced reduction modulo 16, wᵢ = 1 for
multiples of four and 2 otherwise. On Z ≥ 5098 count 14336
and 5098 respectively on these low and middle cells and
zero on all other cells. Define rⱼ to be the **unrounded**
sum of these lower bounds in column j. The two positions
for digit b ∈ {0,1} are 171(j−b) mod 512 and that plus 512.

An [integer recurrence](joint_gate.cpp) gives

    Pr[Z ≥ 5098] = 22598407818996265837015474323098713558 / 2¹²⁹.

Count smaller Z by scanning sites from 127 down to 0. Track
the number of taps, the energy, and whether the support is
already smaller than the last allowed colex support (rank
2⁹⁸−1) at the highest differing site. Try the sixteen starts
r = (1−S)/2 mod 16. Start u at r. Before deciding each tap
charge wᵢ [u]², then update u by its signed tap modulo 32.
Indeed u ≡ r+S−Pᵢ modulo 16 at the time of the charge.
Keep 31 taps and final u = 1−r modulo 32. This last test
selects exactly the right start. The counts use checked
unsigned addition and a separate integer sum over starts.
Direct enumeration gives the same counts in 28504 reduced
word and threshold checks. No independent redraw per
position or separate probability for the other 29 masks
enters this computation.

## The joint price and the cost of counting pairs

Let Gⱼ be the actual image energy, with nⱼ = 4 image cells for
80 ≤ j < 240 and 5 elsewhere. Let aⱼ bound opening and bits.
For j < 240, use the residue classes modulo 16 present in row
floor(j/8) of X₂. In [openingTrace](../StockSource.lean) the
embedded polynomial is supported on multiples of 16, so each
present class can contribute at most eight letters in a plane.
Its weighted digit energy is at most 512 on a class divisible
by four and 1024 on any other. Add 224 for 80 ≤ j < 272.
Write Vⱼ for the original direct lookup by column type. Let E
require Z ≥ 5098 and the following three simultaneous tests.

    16000 ≤ Gⱼ ≤ 31500 for every j,
    S₊ = ∑ⱼ Vⱼ(588 + ceil((aⱼ+Gⱼ)/50)) ≤ 499200000000,
    S₋ = ∑ⱼ Vⱼ(ceil((rⱼ+Gⱼ)/50)) ≥ 500000000000.

The [primary profile test](affine_profile.py) gives a
minimum of 749958017710 over all original rates using rⱼ
alone. All omitted contributions are nonnegative. The direct
sum U of [(52)](joint_blocks.md), and even the corresponding
sum with only one rounding and no bit or opening charge,
are at least S₋. Therefore U > T, and p₀ = 1 on uncovered
histories in E.

For the complete graph check the [ten tests](band_rows.md).
For x from 584 to 588, S₊ bounds every row. For x from
1163 to 1167, take z = ceil((31500+14336+224)/50) and the
larger of the two prices V at each argument. The bound is

    V(z+1167) + 511 V(z+4) = 208339422913 < T.

Conversely, at x = 1167 every omitted column, including the
row's own column, costs at least the smaller table entry at
1167+320, namely 12910340046. At most 38 omissions fit. Here
is the exact count of other j with rᵢ+rⱼ ≥ 58302.

| Number per row | 0 | 105 | 169 | 295 | 325 |
|---|---:|---:|---:|---:|---:|
| Rows | 186 | 30 | 127 | 64 | 105 |

The resulting 77618 hits lose at most 37 per active row.
Hence M ≥ 77618 − 326 · 37 = 65556 whenever required on E.
For each history in E either it is covered, q₀ pays at least
one, or the payment event D holds. This proves (62) from
Pr[E | O] > 1/32. The bound quantifies **aggregation loss**
from counting many hits on one price miss even after graph
optimization. No choice of increasing weights reduces that
loss for the fixed event D.

## Integrating the images

First let d = 0 or 1 bound the number of missing words in
each group. Fill the omitted locations with independent dummy
digit words. The independent grid comparison on the jointly
uniform projection costs at most ρ³⁸⁴⁰⁰ with ρ = 2³²/q.
On the grid all 512 comparison energies G⁰ⱼ are independent.
Each of the eight planes of one word goes to a distinct
column. A missing word changes an energy by at most 128,
simultaneously for every completion. For the range test shrink
both endpoints by 128d. Use G⁰ⱼ + 128d in S₊ and G⁰ⱼ − 128d
in S₋ with the lower lookup index clamped at zero. Failure
of any actual test implies failure of a comparison test.

Use the [exact grid polynomials](shift_budget.py) with 32nⱼ
single and 96nⱼ double letters. Sum coefficients between
lookup changes and pad the integer denominator to 16⁶⁴⁰.
For each sum compute the first four moments of its summands.
If vⱼ, fⱼ are the variance and centered fourth moment then
independence on the grid gives centered fourth moment

    ∑ⱼ fⱼ + 3 ((∑ⱼ vⱼ)² − ∑ⱼ vⱼ²).

Divide by the fourth power of the positive gap between
mean and limit, on the correct side of each test. The
following are strict upper bounds in thousandths, after
density. The range column is a union over all 512 columns.

| d | S₊ high | S₋ low | Outside range |
|---:|---:|---:|---:|
| 0 | 1 | 5 | 3 |
| 1 | 6 | 39 | 5 |

Thus the three tests hold with probability above .95.
Their event is independent of the fresh row 25 mask on O.
Multiplying by the exact mask fraction gives more than 1/32.

For the zero-rank example, in each of 300 products use digit
5 in all eight planes at the first 17 multiples of four and
first 60 other indices, digit 4 elsewhere. The words are
valid representatives. The [right inverse](dense.py) lifts
the target to a setup preserving the earlier observations.
Each cell contributes 4817. Thus Gⱼ = 4817nⱼ and S₊, S₋
are 467952752352 and 521721700458. No density argument is
needed. In a separate replay at the fixed earlier example
proposal and point zero, the full U is 4911481156395.
There are 245708 hits before graph optimization and exactly
232398 after. The upper graph was checked for all 1168
arguments of every row. This single replay checks the
implementation and is not used for the probability bound.

## Verification boundary

Run `python3 -B replay.py NEW_DIR --section band_pair
--section uniform_images` in the original directory. The
[private Lean checks](JointGateScope.lean.in) prove the
count bound on the stock History from the band layout,
monotonicity, large-count event and (45) in `large_count_budget`,
and the scalar improvement for k = 138 by `mean_count_small`.
They also prove the two combinatorial implications
`graph_omissions` and `unavoidable_hits` and the conditional
mean comparison `count_on_slice` with q = 1_E q₀, given
the event mass and pointwise forcing. The mask counting,
setup construction, column computations and interpretation of
these implications are written proofs with external checks.

This rules out removing earlier setup mass using just rank,
even with the exact joint price gate, for the stated comparisons.
It gives no lower bound of interest on (51) under the prior.
It establishes no failure of the protocol and discharges no
field of [Retained.Estimates](../RetainedBudget.lean).
