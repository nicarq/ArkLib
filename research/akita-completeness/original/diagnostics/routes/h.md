# The last six rows rarely cost .975

For every fixed request, the probability of reaching L3 with
[B₀](../image_budget.md) at least .975 is at most **5.2446 × 10⁻⁸**.
B₀ counts expected overflows from the last six physical rows alone.
The setup may have any rank. This estimate uses the original shared
tape and endpoint throughout.

| Threshold | Three fresh passes | Reached with first passes |
| ---: | ---: | ---: |
| .700 | .013737767825 | .013848556275 |
| .750 | .001419348709 | .001430795069 |
| .800 | .000146643273 | .000147825880 |
| .850 | .000015150822 | .000015273006 |
| .900 | .000001565381 | .000001578005 |
| .950 | .000000161770 | .000000163074 |
| .975 | .000000052027 | .000000052446 |
| 1 | .000000016753 | .000000016888 |

For example, on reached histories with B₀ below .8 the full rejection
probability is at most .8 + Δ, where Δ is the [signed increase](../image_budget.md)
with the test accepting all first-half masks. When Δ ≤ .175 there,
the L3 admission is at least 1/40. Thus [exhaustion](../../Challenge.lean)
and the [cap-40 bill](../../RetainedBudget.lean) are each at most

    .000147825880 + Pr[reached, B₀ < .8, Δ > .175] + (.975)^4096.

That probability is unpaid. Even the suffix tail alone is far above
the L3 allocation as an upper bound. There is no change to later
selection or budgets.

## Which image laws are needed

Use [the fresh comparisons and layout](b.md#earlier-comparisons-used)
on their common good submeasure, with exceptional mass below 2⁻¹³⁰.
For each of the 90 [grouped](../../universal/grouped.md) and 36
[high](../../universal/innovate.md) products keep all eight planes
of one product together. For each of the other 24
[fixed products](../../universal/planeall.md) use its eight separate
plane comparisons. In each case a plane has the upper law of G₁₂₈
for increasing tests, allowing the grid density η¹²⁸ with η = 2³²/q.
Here Gₘ is the sum of m independent uniform digit squares on [−8,7],
one quarter with weight one and the rest with weight two.
On the full product grid all eight copies are independent, with
the density paid once. Structural zeros are allowed.

Cap these 150 products at 8100 per plane. Cap the other 32 selected
products in [the same comparison](b.md) at 9300, using 4650 for
each balanced half of the fourth. Besides the common exclusion,
the union price is at most

    150·8 L₁₂₈(8100) + 24·3·8 L₁₂₈(9300) + 8·12·2·8 L₆₄(4650),
    Lₘ(c) = ηᵐ Pr[Gₘ > c].

Charge each remaining image at 14336. The factor 3 covers the
triple selection and 12 the two separate half comparisons, with
the multiplicity two shown explicitly. None of the comparisons
conditions on the values of other products.

## Four words per opening

Fix all data before the ten L2 point coordinates in K, the quartic
field. For each opening row group the physical words by residue t
modulo 16 into sixteen banks of eight. The packing weight wₜ is
one if 4 divides t, otherwise two. Since their sum is 28, the
eight-plane energy vector is the average with weights wₜ/28 of
the bank vectors scaled by 28. Apply Jensen to any increasing
convex function of this vector.

For each bank the following three upper laws suffice. Write
δ = (64,1,0,0,0,0,0,0). Each V denotes the eight digit squares
of one independent uniform field word.

    56(V₁ + V₂ + V₃ + V₄)
    28(2V₁ + 2V₂ + 2V₃ + V₄ + δ)
    224δ.

Choose by the earlier data. A constant bank uses the third law
since every Boolean vertex gives physical words in [−16,16].
Otherwise choose a variable with nonzero polynomial coefficient b
in the bank, by the [multilinear embedding](../../../images/partial.md).
Fixing the other variables makes this an affine draw in direction
bK. Use the [K-line split](../../universal/critical.md#uniform-k-lines-in-one-bank).
If b is not identically in any of the eight special K lines,
it lands in their union with probability at most 8·9/q⁴.
For each line apply the polynomial zero bound to a nonzero
component of b modulo that line. Elsewhere the eight words split
into two bases of four. Averaging the two doubled sums gives the
first law by Jensen.

If b lies identically in one special line, discard b = 0 at cost
9/q⁴. Three pairs and one free singleton give two tests using
three doubled words and one undoubled word. Each test has four
independent uniforms conditional on the other variables. There is
one additional word fixed along this line. It is a function of
the other variables only. When constant it costs δ, giving the
second law. Otherwise the [one-coordinate argument](../../../images/partial.md)
gives uniformity except on mass at most 9/q⁴. Indeed first
integrate the four free words and drop the b ≠ 0 restriction.
Now integrate the additional word. Averaging tests which double
either this word or the singleton gives the first law. This
step precedes extension to the digit grid. Four independent field
words cost η⁴ once across the eight planes.

The additional exceptional mass over all banks is at most
30·16·81/q⁴. With the earlier exclusions and energy caps the total
is below 43 × 10⁻¹². Drop restrictions in each positive upper
comparison only after using their implications.

## A moment for each image in a tile

Let P be the increasing convex majorant of
[direct11](../../l3/rotation.md) in [b.py](b.py). The first six
zeroed rows provide a small cell in every column. In tile z with
n fixed products and u others, suppose k of those others are
selected. Put

    base = (u−k)14336 + 9300k + 224·1[10 ≤ z < 34].

Give each selection in row r the credit aᵣ from _COSTS in [h.py](h.py),
in thousandths. The total over the 64 tiles is exactly 4 Σᵣ aᵣ.
Let cₖ be the sum of the k largest eligible credits in this tile.
For one of its n fixed products let eⱼ be its energy in plane j,
capped at 8100. Let O be the actual opening vector, zero for z ≥ 30.
Use the variable

    Z = cₖ + (1/8) Σⱼ P(base + n eⱼ + Oⱼ).

By Jensen on each plane, summing Z/n over all fixed products
bounds 64 B₀ + 4 Σᵣ aᵣ from above. This uses the actual k of
each tile. The fixed products need no joint law.

To bound the moment of exp(tZ) sum over possible k and multiply
each term by exp(t cₖ). Apply the bank comparison at fixed image
energies and sum its three possible laws when an opening is present.
On a grid law write

    Mⱼ(e) = E exp((t/8) P(base + n e + Oⱼ)).

The conditional bound for that law uses the product of the eight
Mⱼ. It is increasing in each e. For G = min(8100,G₁₂₈) rounded
up to a multiple of 50 the two image comparisons give respectively

    ∏ⱼ E Mⱼ(G)                 for a whole product,
    ∏ⱼ (E Mⱼ(G)⁸)^(1/8)        for separate planes.

The latter is Hölder on the actual submeasure after the opening
comparison. Apply the image and opening densities above once each.
The checker uses the geometric mean of eight powers for both
formulas. Its eighth root rounds up by three integer square roots
and one final increment. Write Uᵢ for the resulting upper moment
including the sums over k and opening laws.

## Combining the moments

Use the rates in _tile of [h.py](h.py). For each fixed product i
put wᵢ = 864/(nᵢ tᵢ). They are positive integers summing to W = 1218.
Hölder with shares wᵢ/W, then exponential Markov, bounds the good
fresh mass above threshold b by

    [exp(−864 (64 b + 4 Σᵣ aᵣ)) ∏ᵢ Uᵢ^wᵢ]^(1/W).

Run `python3 -B h.py` here. The integer check uses
exp(x) ≤ (1−x/2³²)^(−2³²) and rounds up at denominator 2⁹⁶.
It splits the negative exponent into 4096 equal factors.
The columns give the threshold in thousandths, then the moment
bound, fresh total and reached total in trillionths.
[Stock.third_output](../../OutputLaw.lean) supplies the final
factor 1/.992 for the positive indicator. The probability argument
uses the cited written comparisons and has no Lean verification.

The local searches returned [multilinear concentration](https://arxiv.org/abs/1109.5193)
for real polynomials and [norm verification](https://eprint.iacr.org/2026/3335)
for a different protocol. Neither supplies a shared-setup digit
law. No estimate from those papers enters the calculation.
