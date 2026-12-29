# Averaging the L3 shift cost before further observations

## What remains in equation (1)

Use C = B₀ and the event M(a) ≤ 1 on each completed X₃. This is a
permitted choice in [equation (1)](image_budget.md), with no ceiling
exception. Its price D is exactly (40Q−39)₊ by
[Overflow.exact_shift_eq](../OverflowLaw.lean). Keep the tighter
allowance 2.5167 × 2⁻¹³⁶. If the earlier ceiling C is kept, replace
it by min(C,B₀) as allowed there. This only increases the saving
relative to using B₀, with the same exceptional event as for C.
Let S be the three fresh pass indicators
multiplied together. Fix any request and the earlier affine exposure
through X₂. Include the fresh L2 proposal and point or bound the whole
range of ones still hidden. Decide whether a part is covered **before**
observing the new image values used to cover it.

The calculation below proves E[S D 1{covered}] ≤ 2⁻¹⁴⁰ with arbitrary
rank loss. Thus a sufficient remaining hypothesis for every request is

    E[S D 1{uncovered}] ≤ 2.4542 × 2⁻¹³⁶.                      (2)

One may refine an uncovered part and repeat the conditional test on
its children, keeping a disjoint partition. There is one payment on
the union of covered parts because every conditional bill there is
bounded by the same amount. Parts, including those of rank zero,
which have not passed a test stay in (2) with the **exact** price.

[Overflow.equation_one_remainder](../OverflowLaw.lean) proves the
addition for 64 costs of at most 2⁻¹⁴⁶ each, conditional on their
domination, their mean bounds and (2). The grid and physical estimates
are written proofs checked with integers. Lean does not derive them
from the source or prove (2). [Overflow.response_of_exact and
challenge_of_response](../OverflowLaw.lean) retain the same first
passing distribution and three later hypotheses. There is no
conditioning of the L4 input on membership in the covered parts.

## One test and separate payments

Pick any w(a) in [0,1] and functions mᵢ(a) with M(a) ≤ ∑ mᵢ(a).
For example take the conditional overflow counts of disjoint groups
of physical columns. For arbitrary real tᵢ put g = E w, bᵢ = E w mᵢ.
The same w is used throughout. Then

    D ≤ min(1, (1 − 40(g − ∑ tᵢ))₊ + 40 ∑ (bᵢ−tᵢ)₊).

Indeed w(1−∑ mᵢ) ≤ (1−M)₊ pointwise. Split the summed costs at
their thresholds and use D ≤ 1. [Overflow.shift_excess and
equation_one_of_excess](../OverflowLaw.lean) check this for any finite
family. The test used to **define** the exact price is still binary.
Fractional weights let us fix a comparison before seeing the remaining
setup. In a two-state reduced example the two equally likely a values
have savings (2/5,−2/5) and (−1/10,3/10) in the respective states.
Among tests fixed before learning the equiprobable state all four
binary choices have mean price at least 1/2. Weights (1,3/4) give
zero in both states. This example checks the optimization, without
claiming those laws arise from the folds.

For ∑ tᵢ ≤ g−1/40 one can charge each group min(1,40(bᵢ−tᵢ)₊).
If any group saturates, one suffices. A column price bounding the
count only until its own saturation is valid when that saturation
alone forces the group charge to one. This last condition matters
when using [the direct tables](../l3/rotation.md).

## A computable sufficient test on any earlier part

Here use w = 1. This choice covers a portion of (1). The
[dense marginal obstruction](dense.md) precludes requiring this
choice to succeed on every early part. A high conditional price does
not rule out a small unconditional mean even for that choice. There are 64 groups of eight adjacent
columns. In each choose a lower bound r on the joint projected scalar
rank of its n image products, n = 4 in columns 80 to 239 and n = 5
elsewhere. Write d = 128n−r. Choose r independent scalar coordinates
on the affine translation space. Even when the other products reuse
exactly the same tape their joint values **within this selection**
are uniform by equal fiber sizes. A band needs no projection jointly
with any other band.

As in the [suffix estimate](image_budget.md), the cost of using the
32-bit comparison grid is at most ρʳ with ρ = 2³²/q. Put
a = min(32n,r), b = r−a. On that grid a common upper law for the
image energy in one column is

    64(224n−a−2b) + ∑₁ᵃ Uᵢ² + 2 ∑₁ᵇ Vᵢ²

with all letters uniform in [−8,7]. To see this, cap every omitted
word in every plane and exchange each omitted singleton with a retained
double until none can be exchanged. The increase is 64−U² per plane.
All eight comparison columns then use independent digits. Only the r
words are charged density. This removes the dummy random energy on
missing coordinates from the [older group calculation](../l3/tiles.md).
The formula includes r = 0. Constant words can instead be accounted
for at their actual costs, removing their weights from the random
calculation.

Add a known energy cap Hⱼ for the response, opening and bits in column
j. Use direct12 for the first 80 columns and direct11 elsewhere, where
the bit or padding row qualifies. Round energy up to a multiple of 50.
Below saturation these prices bound the expected number of overflows
in that column in units of 1/(512·10⁹). Saturation at 512·10⁹ alone
pays one for the thresholds used below. There is no independence
assumption on the overflow events or the compression bits.

[shift_budget.py](shift_budget.py) obtains exact square counts by
logarithmic differentiation. For P = ∑ X^(u²), R = ∑ X^(2u²) and
F = PᵃRᵇ use PR F′ = (a P′R + b PR′) F. The constant coefficient of
PR is one. Check the mass and first moment. Round prices **up** to bins,
combine identical bins and round probabilities up to units of 2⁻¹⁹².
After each convolution at 400 bits per coefficient round probabilities
up again. The input totals are checked below 2·2¹⁹², so carries cannot
cross coefficients. Collect the excess indices into the last bin.
Only nonnegative charges constant beyond this bin are evaluated.
Reduced enumeration checks all exponent pairs with at most three
letters and 729 ordered pairs of small three-bin arrays.

### Equal thresholds

Take t = .975/64 per group. Cap each sum at 512(t + 1/40) in units of
10⁹. Integrate the clipped excess, multiply by ρʳ and check that the
result is at most 2⁻¹⁴⁰/64. For one column use .975/512 and divide the
budget by 512 instead. Sum the eight individual bounds to get the
required group payment. These are the largest uniform Hⱼ on the
50-unit mesh accepted by the indicated calculation. For n=5 use
direct12 also on later columns in this comparison.

| n | Missing d | One column, .025 bins | Eight, .025 bins | Eight, .01 bins |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 0 | 17,550 | 25,800 | 25,850 |
| 4 | 0 | 23,750 | 31,150 | 31,200 |
| 5 | 64 | 12,900 | 20,650 | 20,700 |
| 5 | 96 | 10,600 | 18,050 | 18,100 |
| 5 | 128 | 8,350 | 15,500 | 15,550 |
| 5 | 160 | 6,050 | 12,950 | 13,000 |
| 5 | 192 | 3,800 | 10,400 | 10,450 |
| 4 | 96 | 16,950 | 23,450 | 23,500 |
| 5 | 256 | none | 5,300 | 5,350 |
| 5 | 640 | none | none | none |

### Unequal thresholds and partial mask observations

For each group round in .1 bins and cap at 100, in units of 10⁹.
Choose the lowest threshold with upper mass **strictly above** it at
most 2⁻¹⁵⁰. Require the threshold below 100. If the sum of thresholds
is at most 499.2 = 512·.975, the charge is zero outside the union of
these upper tails. Each tail costs at most ρ⁶⁴⁰ 2⁻¹⁵⁰ < 2⁻¹⁴⁶.
Choose the test using the known caps and ranks, before seeing new
digits. Different tests that each work uniformly on the part may be
compared at that time without paying for their union.

The following deterministic cap can leave arbitrary L2 mask rows hidden.
In source column k let z be the contribution from fixed masks.
For the remaining rows let R be the sum of their largest 31 absolute
letters per row, G their common divisor and L 31 times their total
absolute sum. The perturbation u lies in Gℤ coordinatewise, has
absolute entries at most R and absolute sum at most L. If all free
entries vanish take u = 0. This follows by the triangle inequality
for signed negacyclic rotations. On a passing L2 proposal the
representative is the signed coefficient. For digit Dₚ and packing
weights wᵢ, every λ ≥ 0 gives the plane energy bound

    λ L + ∑ᵢ max_{v in Gℤ, |v|≤R} (wᵢ Dₚ(zᵢ+v)² − λ |v|).

Take the best tested λ and the trivial 14,336 cap. The plane enters
column (3k+p) mod 512. For the opening, each nonzero multiplier in
[Stock.embedded](../StockSource.lean) is supported at multiples of 16.
Thus any residue class absent in a source row stays absent for all
points. Each present class contributes at most 64 times 8 if divisible
by four and 64 times 16 otherwise. Add 224 in columns 80 through 271.

## Check against the obstruction

Use the [same X₂ and prescribed row 25 mask](shifts.md), leaving all
29 other masks and every L2 point arbitrary. **Stop before** specifying
any of the 115 image products. The largest deterministic Hⱼ is 45,167.
The sums below use unequal thresholds. The full projection is
certified by the right inverse. The other rows of the table deliberately
discard information to test tolerance to rank loss.

| d allowed per group | Sum | Largest threshold | Meets 499.2 |
| ---: | ---: | ---: | --- |
| 0 | 270.4 | 25.6 | yes |
| 64 | 484.6 | 42.7 | yes |
| 72 | 522.4 | 45.4 | no |

Hence the whole image average on this part is below 2⁻¹⁴⁰ even if
additional affine observations have removed up to 64 dimensions in
each group. This includes all completions from the earlier counterexample
with their actual weights. Fixing all 115 products would destroy the
rank guarantee. The failed calculation at 72 gives no lower bound.
The cap on the covered contribution holds for any request because
its proof uses only the tests defining coverage. No probability of
coverage for arbitrary requests has been inferred from this replay.

## Remaining obstruction and recommendation

The missing estimate is (2), including parts on which many images have
little remaining rank and parts with costly responses even at full
rank. On these parts the joint law of the early affine readings and
the sign pattern of the L2 responses matters. Replacing D by a raw
sum of marginal tails throughout would reintroduce the disproved
dense criterion. Instead keep the common weights inside the charge
of each band. For fixed bounds on the weighted bᵢ at each remaining
image value, minimizing the sum of excesses over w and t with
∑ tᵢ ≤ g−1/40 is a finite linear program whenever the bᵢ are linear
in w. Use auxiliary nonnegative variables for the **uncapped** excesses.
The result is an upper bound, and clipping can be evaluated afterwards.
For a first calculation, use weights constant on the sign-sum classes
from [the paired test](balance.md), where the actual joint price has
already beaten the marginal obstruction. This proposal does not imply
a bound on the mass of remaining parts.

Run `python3 -B replay.py /tmp/akita-shifts --section signed_shifts --section direct_rotations`
from the parent directory with a fresh output path.
