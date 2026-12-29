# Middle response and 198 remaining images

Use [sharpone](sharpone.md), [lowcharge](lowcharge.md) and the histogram price in [vectorprice.py](vectorprice.py). For every input and ordinary query the following single remaining hypothesis is sufficient for [Stock.third_of_draw](../DrawLaw.lean).

    Pr_fresh[three successes and J₁₀₂ > 39/40] ≤ .967·2⁻¹³⁶.

The score omits all low and high response values, openings and 102 fixed T₂ images. It keeps the actual 1024 middle response cells, 198 image values, the opening certificates, the quadratic high ceilings and the low fee. The latter three are fixed before L2 masks. No availability of any number of active products is required. The alternative conditional low fee of lowcharge may be expensive and may be large. This note does not prove the remaining probability estimate.

## Fixed alternatives

Choose one row of the table as the score before the experiment. The numerical columns are optional replay maxima, rounded up. The comparison indicates the low charge used in the nonzero records. Other inputs may use lowcharge's other options. For the 4+4 diagnostic use only four eligible earlier and four eligible later rows per cohort even where more are available.

| Score | Primary indices | Low polynomial | Comparison | Maximum |
|---|---|---|---|---:|
| J without middle refinement | none | sharpone C | 7+5 | .912792 |
| J with middle refinement | none | sharpone C | 7+5 | .868356 |
| J with middle refinement | none | lowcharge A | 4+4 | .960138 |
| J₉₀ | 90 | lowcharge B | 7+5 | .959683 |
| J₁₀₂ | 102 | lowcharge B | 7+5 | .974782 |

The first three use U as base price. The last two use [tier174](tier174.md), zero-based groups 0 through 6, with groups 10 and 11 added for J₁₀₂. In particular the extra 12 positions are bands 4 through 9 in rows 26 and 27. Apply the same local rates, prices and fee 154 Σ_g 1/t_g, restricted to the retained groups. The covered argument uses the same primary cutoffs and Hölder on this restricted list. The two B scores share all low and high charges, and their minimum is allowed by the covered check below. No secondary images are priced.

Use the high ceilings of sharpone. For the middle refinement in a response pair p write Q for the pre-draw squared norm ceiling and m for the actual middle energy. Use the smaller of its high cap and

    floor((1+isqrt(65536Q)+16(1+isqrt(65536m))+43348)²/2³²).

This is the same triangle inequality, with 43348≥256·8√448. Keep m in its own physical column and assign the refined cap in the next one. As in lowcharge, apply the low adjustment to the physical column price before any opening maximization.

## Certified opening tiles

Use the usual sorttile price as in lowcharge, including rawsix on rows 16–28 when the certificate is not used. In a certified tile also compute the following bound and take the smaller. Take the four 32-word groups of [open8](open8.md). For a group, let h(e) count one-plane energy e on the extended uniform grid, so h is the coefficient list of A(x)⁸A(x²)²⁴ there. Let M=max h. Up to and including the first mode take charge zero. Above it take floor(log₂(M⁴/h(e)⁴)) for positive counts. Energies of zero count never occur on the grid. The integer convolution of the eight charge histograms gives mass ≤2⁻¹⁷⁸ above 755. Only nonnegative charges occur, so truncating the convolution above any larger value leaves the claimed coefficients unchanged.

Outside the charged failure each of the four groups spends at most 755 total on the eight columns. Multiply each charge by two, giving pooled budget 6040. Each group on one column has energy at most the running maximum over costs up to its own. Upper bound this by its concave majorant in the doubled charge. For one column, merge the four slope lists in decreasing order. This maximizes the sum of the four majorants at every pooled charge, by taking the largest available slope first. Clip the attainable energy at GROUP[0] from open8.

Inverting the resulting piecewise linear bound supplies the least necessary cost for each possible rounded energy. The code starts at the zero-cost ceiling rounded up to a multiple of 50. For each subsequent multiple m it inverts at m−49, since true energies are integral, and rounds the cost down to thousandths. This is [vectorprice.cap](vectorprice.py) with arguments (1,0). Discard costs exceeding the total budget. For each column take the concave majorant of the adjusted price at these costs, with its other residual energy already rounded up in units of 50. Concavity applies to the constructed majorant even if the adjusted discrete price is not itself concave. Merge the eight slope lists and use at most the pooled budget, rounding the last gain upward. The integer sorting keys in vectorprice.parts preserve distinct slope order because all positive denominators are below 2³². The first majorization was for the four groups within a column, the second is across columns. Neither uses independence of different groups or the other retained data.

## Accounting

Use exactly one low polynomial. The common high and low exclusions in O cost less than 2⁻¹³⁶/80 as in sharpone. For E, each of the 120 certified opening groups now pays for 255 subset tests plus the histogram cutoff. Use η and q of open8. The cost including rawsix is at most

    120(65²/q⁸ + 2·256·8!·η³² 2⁻¹⁷⁸) + 2⁻¹⁴⁶ < .004·2⁻¹³⁶.

Use the corresponding exact scores with true energies for P. The no-primary test costs nothing below the floor. Even allowing both B primary lists, the covered price is bounded by

    59·2⁻¹⁴⁹ + 2·2⁻³¹⁹ + 3.003(1200·2⁻¹⁶⁰ + 2⁻¹⁵¹ + 2·2⁻¹⁵⁴) + 2⁻¹⁴⁸ < 2⁻¹⁴³.

The implication into P off E and O is pointwise by the high bound, the signed pair inequality, and the two simultaneous opening bounds. No selection based on observing low or high values is required.

## Checks

Run [middleonly.py](middleonly.py) with the prerequisites of sharpone, lowcharge, tier174 and vectorprice. The optional replay uses the same saved driver interpretation and activity diagnostics as lowcharge.

    python3 -B middleonly.py
    python3 -B middleonly.py ../Roots.lean /tmp/sharpone /tmp/open8 /path/to/runs ...

The synthetic checks change omitted images, openings and low values while retaining the score. Zero inputs pay the positive fee 2f(−4.816) for the relevant polynomial. All 142 records pass each diagnostic. The choices used those records and provide no distributional guarantee.
