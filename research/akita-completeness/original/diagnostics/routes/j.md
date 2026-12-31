# The joint direct price can saturate with 300 independent images

The [image](b.md) and [response](e.md) bounds leave a gap even if we
grant a full joint image grid. Start at L2 with a fixed packed X₂,
draw one uniform setup, and run the stock L2 point, first passing mask
and [entire fold](../../StockFold.lean). There exists such an X₂ with
legal digit strings and all 300 image products jointly uniform over
the field grid for which

    Pr[L2 returns X₃ and its direct price is at least 1.02324] > 1 − 2⁻¹⁵³.

Use the mean of the [direct prices](../../l3/rotation.md) at the
actual physical energies. The claim allows either table wherever
valid, including a columnwise minimum. Thus even clipping at one
and raising to the 4096th power gives a mean above 1 − 2⁻¹⁵³.

This is a lower bound on an upper estimate. The experiment fixes X₂
before drawing the tape. It omits the L0 and L1 equations relating X₂
to that tape. No probability of reaching these arrays in
[the original experiment](../../Challenge.lean) follows. To get a
useful uniform saving by this price, a proof needs information beyond
local X₂ digits and uniformity of L2 images. Actual rejection and
exhaustion remain open.

## A family of packed arrays

Use independent fair bits to choose X₂ once. In a cell,
[pack](../../StockSource.lean) leaves 32 singletons and sends each
of 48 pairs (a,b) to (a+b,b−a), up to permutation. Use two types.

* In rows 0 through 10 set the singletons to −8. For each pair use
  (−8,0) or (0,−8). The 48 differences occupy positions 80 through
  127 and change by −16 on choosing the second option.
* In rows 11 through 29 set the singletons to zero. For each pair
  use (0,0) or (−8,−8). The 48 sums occupy positions 16 through
  63 and change by −16.

Start with the first options. Reserve the first 31 columns with
index modulo 16 below 14. Leave the first reserved column unchanged.
In reserved column r+1, counting from zero, flip just the first pair
of row r for r = 0,…,29. In rows 0 through 28 and the 854 columns
j ≥ 48 with j mod 16 below 14, choose every pair by a separate fair bit.
Leave everything else unchanged.

The first 12 rows are the L1 response. Their logical triples represent
values in [−2184,0]. The opening and image pieces start at cells
12288 and 15808. In each group of 16 cells the two cells of the top
plane are zero. Thus every eight-digit string is in the representative
range. The suffix and padding from cell 29888 are zero. These are
local constraints only.

Subtract the first reserved column from every other reserved column.
The resulting 30 columns form a diagonal matrix with entries −16
times monomials. These are units modulo q and X¹²⁸+1. Thus in each
of ten setup bands the [image map](../../StockSource.lean) onto
30 cells is surjective. The bands are disjoint. This proves the
joint uniformity for **every** fixed choice of the bits.

## A lower tail for the middle digits

For a fresh [L2 proposal](../../StockSampler.lean) each raw letter Y
is 8 modulo 16, since 11 · 31 odd multiples of 8 contribute and all
other terms are multiples of 16. On passage both low cells cost
28672 together in every column. Use the periodic middle digit

    m(Y) = floor((Y+136)/16) mod 16 − 8

even off passage. For a given output position k in any of the 854
columns, count the taps in rows 0 through 28 reading a variable
position. This count Tₖ is common to these columns. Negacyclic
rotation gives 48 possible hits per row. For one row the mean of
4 raised to minus the hit count is at most

    B = 2⁻⁹⁸ Σᵢ binom(48,i) binom(80,31−i) 4⁻ⁱ.

This enlarges the positive numerator to all supports, retaining
the truncated denominator. By independence across rows and Markov,

    Pr[any Tₖ < 139] ≤ 128 · 4¹³⁹ B²⁹ < 2⁻¹⁶⁸.

Fix the entire proposal outside that event. At each individual site
keep 139 independent bits and condition on the rest. Changing a kept
bit moves Y by ±16. Complementing the bits with negative increments
makes m(Y) a shifted binomial modulo 16, centered in [−8,7].
For r = 29/30 the maximum of E[r^(m(Y)²)] over all 16 shifts is
below .607. For one column let Aⱼ be its weighted mean of middle
squares with [weights](../direct_baseline.md) wₖ/224. Jensen gives
E[r^Aⱼ] ≤ .607, with no independence between sites. Different
columns use independent bits at this fixed proposal. Thus

    Pr[224 Σⱼ Aⱼ < 4100 · 512] ≤ .607⁸⁵⁴ r^(−⌈4100 · 512/224⌉) < 2⁻¹⁵⁵.

The sum here uses only the 854 columns. [Physical placement](../../columns.md)
preserves the total energy across all 512 output columns.

## Combining the energies

For one image product let D be the total packed energy of its eight
planes. Put t = 1199/1200, q = 2³²−99 and
M(w) = (1/16) Σᵢ t^(wi²) for i = −8,…,7. Enlarging each field
word to all eight-digit strings gives

    E[t^D] ≤ (2³²/q)¹²⁸ (M(1)³² M(2)⁹⁶)⁸
           < .7 t^⌈22000 · 512/300⌉.

Hence the chance of total image energy below 22000 · 512 is
less than .7³⁰⁰ < 2⁻¹⁵⁴. This applies at fixed X₂. Add the three
exception probabilities without conditioning the middle calculation
on the images.

On passage outside the exceptions the mean energy is at least
28672 + 4100 + 22000 = 54772. The opening, compression and high
digits can only raise it. Both tables dominate
.977 + .00017 (e − 54500) through energy 172032, including the cap.
Averaging gives the claimed price.

At each fixed X₂, the [L2 failure probability](../../EarlyAdmission.lean)
is at most f = .0047198061. First passage multiplies a fresh passing
exception by at most 1/(1−f). All attempts fail with probability at
most f⁴⁰⁹⁶. Averaging over X₂ gives a total exception below 2⁻¹⁵³.
Some fixed choice attains this bound. In fact, all but a fraction
2⁻²⁵ of the bit choices have exception below 2⁻¹²⁸.

Run `python3 -I -B j.py` here. The [checker](j.py) verifies the
packing changes, layout counts, rational moments, table comparisons
and probability arithmetic. The probabilistic construction is a
written argument. The local search on [dependent sums](https://arxiv.org/abs/2610.24197)
prompted checking what remains after fixing the image law. No paper
estimate enters the calculation.
