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
`setup_mass` under Stock.Coins. Its private `baseline` uses
`second_digits`, `second_admission`, `outputMean_step`, `mass_of_failure`,
`first_passes` and `bill_eq` to derive both displayed bounds from
one explicit fresh rejection hypothesis on the zero prefix and
point event. The argument for (*) above, including its application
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
