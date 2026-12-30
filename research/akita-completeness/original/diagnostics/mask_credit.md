# A joint estimate for the ordered count in (45)

Work with the measure of [the ordered count](band_rows.md), including
the original three proposal indicators. Let m be the minimum count
on D and zero elsewhere. Use the notation of [the load test](joint_load.md).
All estimates below apply to each request, even at zero residual image
rank. Write H for the actual energy of the high plane of the **L₁**
response in X₂. It differs from the upper energy B of the L₂ response.

For each passing root choose the eligible products below. Use the
largest credit s in the following table for which H strictly exceeds
the threshold, always allowing zero. In each group use the resulting
cap from [the integer check](mask_credit.py). Use the sum A of the
nine caps in the price test (56), giving C. Form S as in (65) with
the corresponding low RMS bound a. Then

    E m ≤ 2⁻¹⁴⁵ + E[1_{outside C} 1_{outside S or m<65556} m].

This pays for the displayed exclusions in the strict version of
[(45)](mask_bands.md) via (49)–(51). It replaces the charge of (65)
for these choices. Using both sets of exclusions would cost both
charges. The last two columns below give a when all 44 late rows
qualify, first using only those rows and then also using each of the
first 60 rows, when eligible. No independence among those 60 is needed.

| s | H threshold | late only | with first 60 |
|---:|---:|---:|---:|
| 0 | always | 4915 | 2467 |
| 32 | 16074945 | 3439 | 2066 |
| 64 | 26787459 | 2439 | 1749 |
| 96 | 37090811 | 1768 | 1501 |
| 128 | 47269751 | 1342 | 1304 |
| 152 | 55053141 | 1130 | 1130 |

## Why the earlier cost can multiply the low moment

Fix the input, query, successful root proposal and points before setup.
Use the setup event of [anyhigh](../universal/anyhigh.md) at cost
below 2⁻¹⁸⁰. On each surviving setup the probability over the fresh L₁
proposal of passing and exceeding the threshold for s is at most
2⁻ˢ. For positive s take k = ceil(.694 s). With u in {.94,.98,.99},
use the determinant chord there at log cost at most 1.54 times
3, 4 or 5 respectively. For each b in the check use the high digit
bound of [rawcaps](../universal/rawcaps.md#the-high-z₁-bin).
The minimizing choice is deterministic. The check uses a positive
Taylor sum to verify the three logarithm bounds and exp(.694)>2.

For each group the T₁ products are already functions of the setup
and root, before the L₁ masks. Fix the setup and the L₁ proposal,
and average the **fresh** L₂ masks on the extension modulo 16.
For any nonnegative test with nonnegative spectrum up to translation,
the integral is bounded by the sum over modes of the absolute coefficient
times the product of the selected mask characteristic moduli. Each
selected row consists solely of raw T₁ on this group. The other rows
can depend arbitrarily on L₁ and the same tape. Dropping their factors
leaves a nonnegative bound independent of the L₁ proposal. Hence the
L₁ threshold indicator, including passage, multiplies **the entire sum**
by at most 2⁻ˢ before any grid comparison. At zero use one. No uniformity
of the raw products given high H has been assumed. A merely marginal
bound on H would be insufficient for this step.

More generally a test may include unused L₂ mask rows. Fix them before
averaging selected rows. Require conditional mass at most 2⁻ˢ over L₁
and those unused rows at every good setup, with no dependence of the
test on the selected masks. This permits different tests per group
within the same six slots. L₂ passage can always be dropped on the
nonnegative test before averaging. It cannot be put into a characteristic
of the unfiltered masks.

## Using products without a rank test between the early rows

Take e early nonzero fixed X₁ rows and l late rows containing a
complete active native packet, in the group as in (65). All choices
precede setup. Write d = floor(l/2). At a mode use arithmetic-geometric
mean over a single early choice and a cyclic adjacent pair in a fixed
ordering of the late rows. Raise the three absolute characteristics to

    e, d, l−d.

The geometric mean is exactly the original product because each late
index occurs once at each late exponent in the cycle. Omit empty
lists and use a singleton for l = 1. Only one early and at most two
late products are ever compared jointly. Use [sixcolumns](../universal/sixcolumns.md)
for each such triple, [orbits](../universal/orbits.md) for a mixed
pair and [marginal](../universal/marginal.md) for singletons. Two
late rows use the same six-column proof with no extra equation.
There are at most 9·9·6 comparisons with two late rows, counting both
halves of the wrap. The explicit sum of the individual exceptions
is below 2⁻¹⁶⁸. Drop other restrictions on each nonnegative comparison
separately. The grid density costs at most (2³²/q)⁶¹⁴⁴ < 1.001.

Use Cauchy on a single grid to bound an odd absolute power by the
geometric mean of its adjacent even moments. For an even power r,
expand on that grid using r independent copies of the same row mask.
The copies are auxiliary. Each acts on the entire group together.
Symmetry turns the signed difference into a sum. By the subgroup
argument of (66), nontriviality on V₂₂₄ requires the sum to vanish
modulo two, and nontriviality on V₃₅₂ requires vanishing modulo four.
The following integer exponents bound these two probabilities by
2 to the negative exponent. Use the [shell count](../universal/valuation.md)
with 128 classes, the exact two-mask probabilities and monotonicity
of moments of a modulus at most one.

| r | 0 | 2 | 4 | 6 | 8 | 10 |
|--:|--:|--:|--:|--:|--:|--:|
| mod 2 | 0 | 98 | 114 | 120 | 121 | 121 |
| mod 4 | 0 | 129 | 174 | 202 | 219 | 229 |

Interpolate each row linearly for odd powers, sum over the three
exponents and round down to obtain α, β respectively. Apply this to
the centered Uᵏ of (66) for even k. With the same notation, on the
good submeasure intersected with the credit test the moment is at most

    1.001 · 2⁻ˢ (m₂₂₄ + 2⁻ᵅ m₃₅₂ + 2⁻ᵝ (n(9408²−μ))ᵏ).

For each n,e,l,s the checker minimizes v on the grid of step 1/100000
over even k from 2 through 96 such that n(9408²v−μ) is positive and
its kth power exceeds this bound times 2¹⁶⁹. Use v=1 deterministically
if needed, including empty groups. Add n v over the groups and round
up to thousandths to get A. Take a = ceil(18816 sqrt(A/1024)).
The union costs at most 2⁻¹⁸⁰ + 2⁻¹⁶⁸ + 54·2⁻¹⁶⁹. Multiplying by
512·511 yields the claimed debit. No first-passing factor, retained
history or protocol parameter changes.

## Decision and remaining task

Run `python3 -B diagnostics/mask_credit.py` from original. The calculation
checks both sizes, all 70 count pairs and all six thresholds. The numerical
gain is largest on earlier heavy histories. With only two late rows per
group the zero-credit bound is vacuous, but at 96 bits a is 4380.
With no usable rows the deterministic fallback can still be vacuous.
The estimate removes the need to prove a separate joint tail of H and
the low load on these exclusions. It leaves the price misses and the
remaining upper response energies, including the middle digits, on the
true law. The separate (33) and every field of Retained.Estimates remain
as before. These are written deductions and exact arithmetic checks.

## Lean scope and audit

[MaskCreditScope.lean.in](MaskCreditScope.lean.in) is included by
`check.py` in the existing entropy check. On the original History,
`credit_transfer` integrates a final proposal bound against a test
of the first later proposal at fixed tape, points and root. For the
H application take w to be the earlier credit indicator on good data,
r the nonnegative sum over modes divided by the Markov denominator,
and f the joint exceptional indicator. Set all three to zero where
the comparison is unused. The unit and deterministic cases need
no inverse of a zero probability. For the unused-row extension,
average the earlier test over unused masks to define w.

`credit_debit` combines the 54 tests given those conditional and grid
bounds and the pointwise count debit. `credit_count` applies
`counted_rows` to the residual estimate. After this debit it suffices
to prove a strict residual mean below 127 / 2¹⁴⁵. No Lean proof of
this last estimate or the stock Fourier, operator and numerical
hypotheses is supplied. The incremental audit compared all prepared
local inputs to the existing cache, rebuilt OverflowLaw and EntropyLaw,
ran the frozen comparator, elaborated the combined scope with warnings
as errors, and swept the original 125 modules. The comparator still
reports the target open. All 107 scoped axiom reports used only
propext, Classical.choice and Quot.sound. The separate sweep found
no sorry or non-standard dependencies among 2854 declarations.
