# How much L3 success can we guarantee for every input?

Fix arbitrary coefficients and query before the shared setup. Write
q = 4294967197 and N = 1310760. A **written bound** for the unchanged
[exhaustion](../Challenge.lean) is

    exhaustion f r 3 ≤ 1 − q^(−N)/40.

The same upper bound holds for the reached L3 bill, including the
loss for the cap of 40. The saving is smaller than 2⁻⁴¹⁹⁴⁴³²⁰
by (1−99/2³²)^N ≥ 1−99N/2³² > 1/40.
This excludes probability one uniformly. The [current L3 allocation](../RetainedBudget.lean)
2.6/2¹³⁶ + 1/2¹⁴⁹ requires about 134.6 bits. The new bound gives
essentially zero bits. It gives no estimate near 10% or 1%.
The conditional probability estimate below is the main calculation.

## The experiment and where the loss occurs

Fix any tape u and any points p before the L2 trial table. Fix the
earlier history. On reaching L2, [second_digits](../EarlyCells.lean)
gives X₂ = pack y for some logical digits in [−8,7]. We will prove

    freshStep r 2 (fun _ _ X₃ => 1 − admission 3 X₃) u p X₂ ≤ .97      (*)

whenever the 300 L2 images are zero in the field and the ten point
coordinates 5 through 14 at L2 are zero. This is a single fresh L2
trial with zero cost on rejection. It holds for **every** such packed
array, including rank zero, and uses no earlier distributional premise.

The stock [first-passing identity](../OutputLaw.lean) multiplies this
test by the L2 retry weight W₂. From [second_admission](../EarlyAdmission.lean),
W₂ (1 − .0047198061) ≤ W₂ p₂ ≤ 1. Hence W₂ · .97 ≤ 39/40.
For any p₃ in [0,1], both (1−p₃)⁴⁰⁹⁶ and the exact [bill](../RetainedBudget.lean)
max((1−p₃)⁴⁰⁹⁶,1−40p₃) are at most 1−p₃. On earlier stops the two
integrands are zero. Everywhere else the unit bound applies. No selected
history is renormalized or removed from the downstream law.

For a lower bound on the mass where this works, take the first
10 · 1024 · 128 setup words zero. By [images and productRows](../StockSource.lean)
all 300 L2 images then vanish simultaneously, even if changing these
words completely changes the earlier history. [point](../Challenge.lean)
at stage 2 uses p[1]. The ten coordinates require 40 further zero words.
By the product measure on Coins these events together have mass q^(−N).
No condition is placed on any proposal table. This proves the displayed
bound once (*) is established. The enormous loss in this argument comes
from guaranteeing a set by fixing over a million words. We have no
upper bound on the true mass of favorable histories from this count.

## Proof of (*) for arbitrary packed input

At stages 2 and 3, [masks](../StockSampler.lean) uses independent
129-bit draws without a spectral filter. Each draw has a colex rank
from 0 to 2⁹⁸−1 and 31 independent signs. The fresh trial fails only
on the corresponding range check. For a passing L2 mask, apply the
[direct rotation bound](../l3/rotation.md) to X₃. It bounds the
one-trial rejection probability by the mean over the 512 physical
columns of C(E), where C(E) is [direct12](../l3/direct12.txt) at
energy E rounded up to a multiple of 50, in billionths. Its column
prices include the factor 512 and can exceed one. This is the written
padded Fourier bound with exact table verification. Its local hypotheses
hold because the logical values before packing are radix-16 digits,
bits or zeros. No assertion about independence of columns is needed.

In each cell [pack](../StockSource.lean) leaves 32 singletons and
maps 48 pairs to sums and differences. Packed energy equals the
logical sum of squares with weights 1 on multiples of four and 2
elsewhere, of total weight 224. Thus every packed input coefficient
has magnitude at most 16 and each cell has energy at most 14336.

By [l3_layout](../StockFold.lean) and the [physical addresses](../columns.md),
each column gets two low, two middle and two high response cells.
The lows cost at most 28672. The 240 opening cells start at cell 3072.
At zero coordinates, eqWeight is scalar one for j=0 and zero for every
other ten-bit j. The embedded scalar one acts by the identity, hence
openingTrace returns the first packed cell of each X₂ block.
On [−16,16] its eight digits have bounds 8, 1, then six zeros.
The 2400 image cells vanish. The 192 compression cells starting at
5712 occupy distinct columns and cost at most 224 each. Padding vanishes.
Charge 224 in **every** column for compression. The additional cost d
including openings is therefore bounded by 14560 in 30 columns, 448
in 30 more, and 224 in the other 452.

Write Y for any raw L2 response coordinate. On the passing range
[−2184,1911], its representative is Y and the middle and high digits are

    m(Y) = floor((Y+136)/16) mod 16 − 8,
    h(Y) = floor((Y+136)/256).

Use m on all integers and majorize |h| on passage by the even function
H(Y) = min(8, floor((|Y|+136)/256)). This permits dropping passage
after upper bounding by a nonnegative cost.

For each d, the [checker](direct_baseline.py) constructs an increasing
convex piecewise linear function F on [0,128], in billionths, with

    F(x/448) ≥ 10⁹ C(28672+d+x)    for each integer 0 ≤ x ≤ 57344.

Here C is expressed in probability units. Start at the integer knots
with one extra step of 50, propagate nondecreasing slopes forward,
then lift the whole function by the largest rounded interpolation
deficit if positive. Check every integer x. Sample a middle site i
and a high site l with their respective packing weights divided by 448,
using product weights. For **each** mask their average of
m(Yᵢ)² + H(Yₗ)² is the extended middle and high energy divided by
448. Jensen therefore bounds the cost by the same weighted average of
F(m(Yᵢ)² + H(Yₗ)²). This use of product weights is just an identity
for two sums. The two responses use the original common signs.

### Bounding every such pair

Reverse all L2 signs at once. This preserves the fresh measure, flips
both Y values, and preserves H. For each d the checker verifies

    (F(m(y)²+k²) + F(m(−y)²+k²))/2
      ≤ A + ∑_{a=1}^4 bₐ (D_{a+1}(y)−Dₐ(y)) + ∑_{t=1}^k cₜ

for y = 0,…,255 and k = 0,…,8. Here Dₐ(y) = cos(aπy/128) for
a = 1,…,4, and D₅ is identically zero. Both sides are 256-periodic
in y. The nonnegative b and c were found by linear programming.
The script recomputes a sufficient intercept A using lower endpoints
for the cosine differences, with rounded square roots from
[cos_range](../l3/certificate.py). No optimizer output is trusted.

Conditional on the supports, each Yᵢ is a sum of independent signs
times integers v of magnitude at most 16, by the signed rotation in
[response](../StockSource.lean). The cosine expectation is the
product of cos(aπv/128). For a from 1 through 4 the arguments have
absolute value at most π/2. Thus these products are nonnegative
and nonincreasing in a. Every correction with b has nonpositive
mean. We take this mean **without** conditioning on the high digit.

For the high site, H ≥ t implies |Yₗ| ≥ 256t−136. By the
[colex inclusion argument](../l3/shape.md#the-truncated-support)
the probability of including any j specified taps in one support is
at most .246ʲ. The checker repeats the prefix count at every j ≤ 31.
For each raw cell, averaging the signs first and expanding in
cosh(θv)−1 gives an exponential moment at most

    ∏_v (1 + .246 (cosh(θv)−1))
    ≤ exp(.246 · 56 · (cosh(16θ)−1)).

Indeed the even power series bounds each excess by v²/256 times the
one at 16, and ∑v² ≤ 14336. Multiply across 30 independent masks.
Use 1 for the first two tails. For t = 3,…,8 use

    Pₜ = 2 exp(30 · .246 · 56 · (cosh(16θ)−1) − θ(256t−136))

at θ = (60,84,108,131,155,178)/10000 respectively, by exponential
Markov and symmetry. The checker uses rational upper endpoints via
exp(x) ≤ (1−x/2²⁴)^(−2²⁴) for x < 2²⁴ and upward-rounded powering.

| d | A | Ceiling for A + ∑ cₜ Pₜ in billionths |
| ---: | ---: | ---: |
| 224 | 658272716 | 761916009 |
| 448 | 682675412 | 789660389 |
| 14560 | 3748464628 | 4239837719 |

Weighting these by 452, 30 and 30 and dividing by 512 · 10⁹
gives 123817744827/128000000000 < .97, proving (*). No low, middle,
high, rank, or selection independence was assumed.

## What this settles

[DirectBaseline.lean](DirectBaseline.lean) proves the exact mass
`setup_mass` under Stock.Coins. Its `images_zero` proves that the
zero prefix makes every stock image zero. Its `selector` and
`opening_select` prove the effect of the chosen point coordinates
on the actual opening at every index. Its private `baseline` uses
`second_digits`, `second_admission`, `outputMean_step`, `mass_of_failure`,
`first_passes` and `bill_eq` to derive both displayed bounds from
one fresh rejection hypothesis for packed inputs with zero images
and opening equal to the first cell of each block. The Lean
premise uses exact integer zeros. The written argument for (*)
also allows images that vanish after field reduction. The proof
of (*), including its application
to the stock array and the Fourier table, is written mathematics
with exact numerical checks. The Lean result is conditional on (*).
The private declarations can be checked after the original build
with that build's lean directory and Mathlib on LEAN_PATH.

    python3 -I -B diagnostics/direct_baseline.py
    (cd l3 && python3 -B direct.py && python3 -B rotation.py)
    lean -DautoImplicit=false -DwarningAsError=true diagnostics/DirectBaseline.lean

This discharges the need for any rank, independence or distribution
hypothesis on X₂ to prove (*) on the stated set. It does **not**
discharge a field of Retained.Estimates, the surviving charge, or
[equation (33)](mask_bands.md). On the complement the estimate is
still 1. For a useful bound the central problem is the contribution
of the ordinary nonzero images together with the response and
openings under the same setup.

## Check on the downstream allocation

I kept the cap at 40. To check the suggested sensitivity calculation,
write e = 1/8192 in units of 2⁻¹³⁶. For a hypothetical cap k ≥ 40
with all other tests unchanged, the retained weight at L3 grows
by at most k/40 since min(k,W) ≤ (k/40) min(40,W). The downstream
integrands are nonnegative, so their previous **assumed** bounds
can be scaled by the same factor. [The uniform budget](../RetainedBudget.lean)
charges L3 four times and L4 three times. With
[above](../PolicyLaw.lean) at a = 1/k and the .992 firstThree
comparison, the fresh shortfall room is

    .992 · ((256 − 3e − (k/40)(3(72.5+e) + 8 + 20 + e))/4
            − 2¹³⁶ (1−1/k)⁴⁰⁹⁶).

The checker computes 2.603708, 1.080657, .061664 and −.452172
rounded down to millionths at 40, 41, 125/3 and 42 respectively.
This includes unused slack. The unchanged third field asks for
2.5792. A negative result rules out this conservative allocation,
with no implication for the actual continuation costs or exhaustion.

## Why the maximum low charge stops working

There is a quantitative obstruction to extending this proof by
retaining the 28672 charge on general earlier folds. Fix only the
earlier tape, points and reached X₂ of the [first rank-zero
replay](residual_tape.py). The rank here refers to the remaining
setup variation on the chosen earlier observation. Reopen **all**
L2 proposal words, including their supports. Write dⱼ for the actual
opening, image and bit energy. This is already fixed because the L2
suffix uses no mask-dependent quotient. Let U be the mean of the
direct prices at dⱼ + 28672 + Mⱼ + Hⱼ where Mⱼ and Hⱼ are the actual contributions
to **physical** column j from middle and high digits. One may use the smaller direct11 price where valid.

    Pr[pass₂ and U ≥ 1 | these earlier data] > .992.

This is a **lower bound on saturation of an upper bound**. The
history may have extremely small mass. The statement gives no lower
bound on rejection, exhaustion, the graph cost, or their global means.

### Proof over the whole fresh L2 table entry

At each raw site k write Yⱼₖ for the single L2 letter at input
column j < 1024 and let θ = π/128. Put

    Zₖ = (1/1024) ∑ⱼ cos(θYⱼₖ),     Z = ∑ₖ (wₖ/224) Zₖ.

For j ≠ l the expectation of each cosine product is the average
of the characteristic functions of Yⱼₖ ± Yₗₖ at θ. At fixed k
the tap vector for such a sum is the signed permutation in each
row of xⱼ ± xₗ, where xⱼ stacks the 30 original packed cells of
column j. The same permutation acts on both columns. All magnitudes
are at most 32. The sign expectation is a product of nonnegative
cosines. [low_ceiling.py](low_ceiling.py) checks
1 − cos(θv) ≥ v²/3500 at each such magnitude.

For each row the prefix includes all 31-subsets of 0,…,125,
of mass at least 22/25. On this part the expected product
is at most the 31st power of the average of the 126 cosines.
Indeed, at fixed sum averaging two entries increases the elementary
symmetric sum by their squared half-difference times the nonnegative
degree-29 symmetric sum on the rest. Among maximizers take one
minimizing the sum of squares. Its entries must all be equal.

Let B be the sum of the squares of the 126 available coefficients
in that row, and b = 31 B / (126 · 3500). The expected product
on the complete piece is at most exp(−b). Bound every other piece
by 1. Since every packed cell on this trace has energy at most 6638,
B ≤ 4 · 6638 and 0 ≤ b ≤ 2. The resulting bound

    3/25 + (22/25) exp(−b) ≤ exp(−.7 b)

follows from convexity of the logarithm of the left side as a
function of b and the two endpoint checks. Its second derivative
is the product of the two positive summands divided by their
squared sum. Multiply across independent rows.

For a column j let Rⱼ sum its two largest squared entries per row
over the 30 rows. Whatever the rotation, the two deleted entries
of each combination cost at most twice the sum of the corresponding
squares from both columns. Thus the total remaining B is at least

    ‖xⱼ‖² − 2 Rⱼ + ‖xₗ‖² − 2 Rₗ − 2 |⟨xⱼ,xₗ⟩|.

Checking all 523776 unordered pairs gives minimum 153517. This
requires one integral Gram matrix of order 1024. All dot products
fit in signed 32 bits even under the bound 3840 · 16² on absolute
partial sums. Jensen across k and the diagonal bound 1 give

    E Z² ≤ 1/1024 + (1023/1024) exp(−.7 · 31 · 153517/(126 · 3500))
         < .001501.

On passage let E be the mean of the 512 augmented energies in U.
The fixed dⱼ have mean at least 24931. By the address identity,
the weighted mean of the 1024 · 128 middle squares is at most
(E−24931−28672)/448. The high digit contributes a full period to
the cosine. For each middle digit m and low digit ℓ,

    (16m+ℓ)² ≤ (16|m|+8)² ≤ 342m²+234.

Using 1−cos x ≤ x²/2 and π² < 10 gives

    1−Z ≤ (10/32768) (342 (E−24931−28672)/448 + 234).

Both price tables, including their caps, dominate
.977 + .00017 (e−54500) for every possible energy e ≤ 172032
by an integer row check. Consequently Z ≤ 17/25 implies U ≥ 1
on passage. Subtract .0047198061 for failed L2 trials and
.001501 · (25/17)² for the exceptional Z by Markov. This proves
the saturation claim. The argument needs neither passage-conditioned
moments nor independence across columns. The private Lean theorem
`saturates` checks the last implication given the admission, moment,
energy and price inequalities. The Gram calculation, colex comparison
and application to the replay are written with integer checks.

### A direct test that keeps both low cells

The following **diagnostic** uses one passing raw L2 proposal on
each of two existing earlier histories. It compares actual fixed
offsets, including the actual bits, and uses only direct12.
A preliminary replay charged all bits at 224 and read the low cells
from fixed rows. That row choice was wrong for two thirds of columns.
For physical column j, rows j mod 3 and (j mod 3)+3 contain the lows.
The checker now verifies these against both original sources at
171j mod 512 and that value plus 512. This correction affects the
maximum-low replay comparison. The proof above only sums middle
energy across all columns. Values are rounded to six places.

| Rejection upper price before clipping | First | Dense |
| --- | ---: | ---: |
| Actual column totals | .146091 | .798736 |
| Maximum low, actual middle and high | 3.972376 | 1.221371 |
| One site per cell, aligned | .533997 | 1.026862 |
| One site per cell, shift by 20 | .539579 | .871789 |
| Two sites per cell, shift by 20 | .310418 | .851556 |
| Four sites per cell, shift by 20 | .218524 | .832406 |
| Convex majorant on the full column | .148116 | .809554 |

Number the six response cells in physical row order from 0 to 5.
Within cell r rotate the digit squares by 20r positions, or leave
them aligned. Both permutations preserve w. Split each cell into
groups by the index modulo 128/s for s sites per group. Add across
the six cells on a common group, with weights w. Divide the result
by the group's single-cell weight and multiply by 224. With group
probabilities proportional to that weight the mean is the true
response energy. Apply Jensen to the total after including dⱼ.
The script checks a convex majorant on every possible integer energy
by lifting both endpoints of each 224-wide interval by its maximum
chord deficit and then propagating nondecreasing slopes. The
final evaluation rounds energy and interpolation upward.

Reproduce both witnesses and all arithmetic from the original
directory with NumPy and a C++20 compiler.

    python3 -I -B diagnostics/low_ceiling.py

As a sensitivity check, keep the 30 support ranks of each replay fixed.
In addition to its original sign vector from Random(69), generate 255
more full vectors of 930 sign bits from the same generator. The
script evaluates each vector with the same negacyclic linear map,
checking the first against the integer decoder. These are **sample
means**, with the price left unclipped and zero on a failed L2 trial.
They do not certify expectations over signs or supports.

| Price | First mean | Dense mean | Dense count ≥ 1 out of 256 |
| --- | ---: | ---: | ---: |
| Actual column totals | .142778 | .756106 | 44 |
| One site per cell, aligned | .528146 | .981593 | 72 |
| One site per cell, shift by 20 | .528173 | .835495 | 57 |

The shift illustrates the cost of aligning individual sites. It
has no general optimality guarantee. The one-site rule needs only
six raw letters at once. All six are signed sums with common taps,
so even a singular conditional distribution is well defined.
The next useful calculation is to integrate that six-letter cost
over fresh signs **before** averaging earlier data. A tractability
test is whether a certified price below one survives on both
replays after all 930 signs are restored. No frequency of either
history follows from this experiment. A proof for every input
would still have to average the resulting costs with the offsets
and shared setup, using the actual mass of the remaining histories.
