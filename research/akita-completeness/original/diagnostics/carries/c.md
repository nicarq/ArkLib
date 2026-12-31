# Both signs can keep the direct price above one

On the [dense affine slice](../dense.md#a-slice-with-all-300-images-free)
the probability exceeds **.051** that the [direct price](../../l3/rotation.md)
exceeds one for both signs of L2 row 25 and **every choice of the other
29 masks**. This includes every combination of row reversals, for every
L2 endpoint. The probability is over one row 25 word and the remaining
uniform setup on the slice. The first L2 attempt always passes there.

This limits the use of that upper estimate on a particular reached
prefix. It gives no lower bound on rejection or exhaustion. It also gives
no useful mass for the slice under [the original law](../../Challenge.lean).
A proof using this estimate must account for how often such prefixes arise.
Neither the unrestricted bound nor [the third estimate](../../RetainedBudget.lean)
follows.

## Reversals on the two stock outputs

Use the [stock fixtures](../breadth/stock.md). Hold the setup and points
fixed. Write the raw L2 response as Y and the contribution of a single
row as A. The pair Y and Y−2A shares the translation Y−A. Decompose each
member only after checking the full range. All 60 reversals pass. The
[fold](../../StockFold.lean) keeps the last six X₃ rows fixed at L2.
The table gives sums of packed squares over the 512 columns and direct
prices rounded to five decimal places.

| Replay | Low | Middle | High | Suffix | Full price |
| --- | ---: | ---: | ---: | ---: | ---: |
| Trace | 4946955 | 4945147 | 112218 | 12765133 | .14356 |
| Trace reversing 25 | 4913827 | 4945557 | 113984 | 12765133 | .14033 |
| Dense | 11759324 | 10804443 | 62740 | 11586045 | 9.53452 |
| Dense reversing 25 | 11759324 | 9758963 | 123343 | 11586045 | 7.64933 |

The trace prices range from .13948 to .14500 across the 30 reversals.
The dense prices range from 7.64933 to 9.62644. In the original dense
output, keeping the suffix and low cells alone gives .40215. Keeping
the suffix and middle cells alone gives .22098. Keeping both gives
9.41824 before adding the high cells. These omissions diagnose the
price. They need not correspond to legal outputs.

## Retaining 882 contributions from T₁

L2 row 25 occupies cells 25600 through 26623 in X₂. They come from
[image](../../StockFold.lean) indices 76 through 84 since T₁ starts
at 15808 with 128 cells per image. In 882 of the 1024 raw columns the
packed cell of this row is constant −8. The [earlier count](../joint_gate.md)
used the 601 where all other rows vanish. The following bounds keep
all 882. The sum of the 31 largest magnitudes in each row, added
across rows, never exceeds 323 in a raw column. This proves the
[L2 pass](../../StockSampler.lean) claim for all words.

Write S for the row 25 sign sum, Pᵢ for its prefix sum through i, and
wᵢ for the packing weight, one at multiples of four and two elsewhere.
The row contributes 8(S−2Pᵢ) by negacyclic wrap. Since S is odd, its low
digit is −8 for either sign. Write [x] for balanced reduction modulo 16.
The two middle digits before adding the remaining rows are [uᵢ] and
[1−uᵢ], where uᵢ = (S+1)/2−Pᵢ. Define one score for all 882 cells,

    W = Σᵢ wᵢ min([uᵢ]², [1−uᵢ]²).

In each such raw column let M be the sum of all magnitudes in the other
29 source cells. Let D sum their 31 largest magnitudes per cell.
Their contribution δ satisfies |δᵢ| ≤ D and Σᵢ wᵢ |δᵢ| ≤ 62M by the
31 rotations and wᵢ ≤ 2. On W ≥ t use these two energy floors,

    low      ceil(max(0,1792−62M)² / 224)
    middle   ceil(max(0,√t − √224 floor(D/16))²).

Indeed the low magnitude is at least 8−|δᵢ|, so weighted Cauchy gives
the first line. For either orientation the middle argument changes
by floor(δᵢ/16). This lies between −1−floor(D/16) and floor(D/16).
The shift −1 takes [uᵢ] to the negative of [1−uᵢ] and conversely.
Distance to 16ℤ is 1-Lipschitz. Thus each middle magnitude is at least
the smaller original magnitude minus floor(D/16). The weighted triangle
inequality proves the second floor. These arguments permit arbitrary
translations obeying the two bounds, even different ones for each sign.

## Counting and averaging once

The checker counts [colex words](../../StockSampler.lean) by the
[descending recurrence](../joint_gate.md#observations-and-a-single-mask-word)
with the new score. Start at r = (1−S)/2 modulo 16. Before tap i
charge the smaller square at the current residue, then add that tap
modulo 32. Require the final residue 1−r modulo 32. This selects the
unique correct start since 2r ≡ 1−S modulo 32. Negating all signs
exchanges r with 1−r modulo 16 and preserves W. Double the counts for
starts 1 through 8. The states retain tap count and comparison with
the last permitted support. Pack the score counts in base 2¹³⁰.
At each state every surviving prefix has a completion and distinct
prefixes yield distinct words, so the counts cannot carry. Reducing
the truncated polynomial modulo 2¹³⁰−1 sums its coefficients exactly.

Scatter both floors using the [actual addresses](../../columns.md).
Add the image energies and omit all remaining cells by monotonicity.
The fixed column uses the dense replay's image energy 4817 per cell.
For the slice use the 38400 jointly uniform field words proved in
[dense](../dense.md). Replace their digits by independent full
eight-digit strings and pay (2³²/4294967197)³⁸⁴⁰⁰ on failure.
On this grid distinct physical columns use disjoint digits.
The [integer moments](../joint_gate.py) compute the mean μ and fourth
central moment V of the sum of direct entries after rounding energies
up to multiples of 50. Each digit has the uniform law on −8 through 7.
For independent columns the fourth central moment is the sum of the
individual fourth central moments plus six times the sum of variance
products over unordered pairs. With H = 512·10⁹ and μ > H, charge at
most the field factor times V/(μ−H)⁴ for a sum at most H.

| t | Words with W ≥ t | Fixed sum | Grid μ above | Failure below |
| ---: | ---: | ---: | ---: | ---: |
| 3575 | 35389415253135565526038977052141649820 | 519622265686 | 522034016565 | .097 |
| 3650 | 33052158733079695559433021478820228296 | 530738090217 | 533231747729 | .0052 |

The masks are independent of the remaining setup. Use the first row
for 3575 ≤ W < 3650 and the second for W ≥ 3650. Multiplying the two
disjoint counts by .903 and .9948 respectively and dividing the sum
by 2¹²⁹ gives more than .051.

Run `python -I -B c.py "$TMP_REPLAY"` with the [two replay directories](../routes/README.md#reproduce).
The checker compares all 3072 original response energies on each
replay and tests the score counts against enumeration at smaller widths.
The [antithetic coupling search](https://arxiv.org/abs/2610.01120)
suggested keeping one shared shift. No estimate from that paper enters
the count.
