# The usual pair graph exceeds (45) under the original prior

Use the [single active native row](band_pair.md) and the direct
version of [(25)](residual.md#a-deterministic-implication-at-any-rank).
At each earlier observation with X₂, images and opening fixed,
test the graph containing exactly the ordered pairs at cyclic
distance greater than two. Enable it whenever (25) holds at
1167. Even if edges on failed trials are dropped,

    Pr[enabled, all three pass, r₆ + r₉ > 1167] > 2⁻⁹⁹.           (48)

Thus (45) is **false for this choice of edges**, regardless of
the moment functions and partitions. This includes the version
adding neighbors to that graph and enabling whenever its own
test passes, by monotonicity. Equivalently any graph meeting
(45) must leave (6,9) off on all but at most a 2⁻³⁹ fraction
of the event in (48). The same holds for (9,6).

The qualifier about the graph is important. In particular
this does not disprove (45) restricted to uncovered histories
or to histories with a positive residual price. It does not
give a lower bound on (18), retry exhaustion or the likelihood
of a bad downstream state.

## Setup law after the counted proposals

Fix any root mask, the point table and L₁ masks satisfying
the counted event of (47). The tape is still uniform. We need only **marginal** image laws
on this tape. Each exposure below is separate. All lookups
are as in [StockSource](../StockSource.lean) and
[StockFold](../StockFold.lean).

For degrees n = 128, 256 and 2048, the order of q modulo 2n
is n/2. Hence the two factors of Xⁿ+1 over the field are
X^(n/2) ± i with i² = −1, by the degrees of the irreducible
factors of the cyclotomic polynomial. On either sign a nonzero
short vector remains nonzero. Indeed a pair of corresponding
entries a,b reducing to zero has a²+b² = 0 modulo q, hence
a = b = 0 by size. Thus multiplication by any nonzero input
cell here is a bijection. A free setup cell on such an input
makes the whole product uniform. If the entire input is zero
the product contributes zero. This argument never assumes
that all the products are independent.

Index a T₂ product by input row r and image band b in [0,10).
Its 1024 setup cells of 128 words start at 1024b. Only the
following fourteen rows can be active, by the support enumeration
in [band_pair.py](band_pair.py).

    0,4,6,7,8,9,12,14,15,16,17,18,23,29

Charge all digits at their maximum for 25 products. These are
rows 6,7,8,9,15 at b = 0,1,4,6, row 29 at b < 4 and row 18
at b = 0. For the other 115 products use the uniform or zero
law on good parts as follows. Number big tape slots in units
of 2048 words, each containing 16 small cells.

* Rows 0,4 of the response and row 12 of the opening depend
  only on the fixed root response and the held masks and point.
  For example their response source columns are in [0,22)
  and [85,107) and have no variable X₁ entries.
* All of X₁ is determined by the twelve native tape slots,
  big slots 66 through 76 for the outer product of root block
  six, and the first 32 slots for the compression products.
  The root aQuotient uses only native positions. The union
  can touch only bands 0,1,4,6 of T₂. Hence for rows 6,7,8,9,15
  use all other bands. Row 14 only needs the native slots,
  and its input occupies [32,64) within a band. This interval
  misses every native slot in every band.
* Row 16 contains the entire T₁ image of row 6 at [192,320).
  Similarly rows 17,18 contain the images of 15,21 at
  [320,448), [64,192). These T₁ products use big slots 0
  through 11 and 96 through 101. Their multipliers are fixed
  and nonzero. The indicated intervals avoid the slots in
  every band except the charged case (18,0). In row 16 the
  other product, from row 9, reads only the same slots.
* Row 23 contains T₁[65] at [576,704). Its multiplier depends
  only on the native tape slots and reads big slots 194
  through 204. Both sets miss the indicated interval in
  every band. If this multiplier vanishes the entire row is
  zero. Otherwise the output is uniform and its zero atom
  can also be retained. For these three preceding rows and
  row 23, an entire packed product vanishes only when the
  original product does, by invertibility of the integer
  packing pairs over the rationals and radix recombination.
  If the row-6 product alone vanishes while row 9 survives
  in row 16, use the exception below.
* For row 29, T₁[109] occupies [64,192). Root T₀[6] is
  uniform. Outside its zero atom the reduced outer image
  of slice zero is uniform because its key slots 66 through
  76 are free given the native slots. If that outer image
  is nonzero, some first compression bit in X₁ row 109 in
  big columns 152 through 183 is nonzero. All of those
  setup slots are still free given X₁. Thus T₁[109] is
  uniform on that exposure. For b ≥ 4 the indicated
  [64,192) in the band misses all setup slots used to
  determine X₁, including the native slots in bands 4
  and 6. Every additional read through X₂ lies below
  small cell 4096. Consequently the interval is still
  free even with X₂ fixed. A nonzero T₁[109] suffices.

The four possible losses from zero tests are T₁[6], T₀[6],
the reduced outer image and T₁[109]. Their total mass is at most
3q⁻²⁰⁴⁸ + q⁻²⁵⁶ < 3q⁻²⁵⁶. Use the common good event only
to restrict nonnegative integrals on each marginal exposure.
Do not assert uniformity after conditioning on its intersection.

## Certifying the graph on enough tapes

The [integer checker](band_edges.py) verifies the slot
disjointness, order calculations and the following table bounds.
Let fⱼ include the maximum 14336 for each active opening cell
or charged image cell and 224 for a possible bit cell. Let nⱼ
count the other potentially active T₂ digit cells at j.
There are 920 across the columns. Denote their energies by Y.
Write vⱼ for direct12 below column 80 and direct11 thereafter,
using the table endpoint beyond saturation. With actual base
energy gⱼ including the bit cap the direct test is

    Wⱼ(x) = vⱼ(ceil(gⱼ/50)+x),      gⱼ ≤ fⱼ + ∑ Y.

On each marginal good comparison every nonnegative increasing
test of one Y vanishing at zero costs at most (2³²/q)¹²⁸ times
its mean on the uniform grid. The normalized counts of that
grid are the coefficients of

    16⁻¹²⁸ (∑ X^(u²))³² (∑ X^(2u²))⁹⁶,   −8 ≤ u < 8.

One cell uses one digit of each of 128 distinct field words.
The comparison extends the field representatives to the
entire radix-16 grid and uses the packing weights.

On the common good event the probability mass with any
Y > 6600 is below 7/1000 by summation. For a column set
F(y) = vⱼ(583+ceil((fⱼ+nⱼ y)/50)). By monotonicity,

    Wⱼ(583) ≤ F(4950) + ∑ (F(Y)−F(4950))₊.

Indeed the right side pays for the largest Y and covers
the case with none. Summing the marginal grid comparisons
bounds the unnormalized good mean of ∑ Wⱼ(583) by
390100410554. By Markov and the preceding union bounds,
the simultaneous conditions

    every Y ≤ 6600,        ∑ Wⱼ(583) ≤ 450 · 10⁹

hold with probability above 1/10 over the original tape.

Under these conditions ceil(gⱼ/50) is at most 838 in the
first 80 columns and 688 elsewhere. For x ≤ 583 the sum
in (25) is already bounded by the flat sum above. For each
584 ≤ x ≤ 1167 let m be the corresponding ceiling for each
table v, and take maxima across both tables:

    A(x) = max v(m+x),
    C(x) = max_{0≤z≤m} ceil(10⁵ v(z+1167−x)/v(z+583)).

The denominators are positive. Each row of the graph omits
five vertices including itself. The sum in (25) is at most

    5 A(x) + 450 · 10⁹ C(x)/10⁵ ≤ 497052375330 < 499200000000.

This test is before the L₂ proposal. The last probability
factor of (47) is uniform given all those earlier data.
Thus (48) follows from 2⁻⁹¹ · (1/10) · (1/24) > 2⁻⁹⁹.
No opening, image, bit or mask was independently resampled.

## Can the two edges be removed?

Yes on the entire event just used to prove the lower bound.
Delete (6,9) and (9,6). The only affected rows have omitted
sets [4,10) and [6,12). At x above 583 replace 5 A(x) in
the calculation by the sum over the six omitted columns
of vⱼ(x+ceil((fⱼ+6600 nⱼ)/50)). The checker bounds the two
resulting maxima by 490524940292 and 474587030188. Every
row still has neighbors.

This gives an earlier-observation rule. Try this deletion
whenever the original graph is certified. Keep it if both
row tests still pass, otherwise use the original graph.
This leaves the original certificate domain and q₀ unchanged.
It avoids the entire contribution to the lower bound proved
above. It gives no upper bound on the other pairs or on the
same pair outside that event.

[The Lean checks](EntropyScope.lean.in) `enabled_floor` and
`band_obstruction` verify the budget comparison and the
implication from a lower bound on a single enabled pair to
violation of the sum for every admissible band test. The
specific support, field and table arguments are written
deductions with exact computations, outside Lean.
