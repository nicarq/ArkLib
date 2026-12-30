# How much of the joint law must survive elimination?

Use the direct tables, graph tests and minimum counts of
[(51)](band_rows.md#an-explicit-count-between-two-computable-bounds).
Write D for the original payment event, T = 499200000000, gⱼ for
the pre-mask offset in energy units and Bⱼ for the four middle and
high energies in column j. Write Lₜ for one low energy at position
t, so Rⱼ = Bⱼ + Lₜ + Lₜ₊₅₁₂ where t = 171j mod 512. Put

    U = ∑ⱼ Wⱼ(ceil(Rⱼ/50)),     M = ∑ᵢ mᵢ.

On D the original comparison requires U > T. Here is a test of
whether keeping all two-column laws will suffice to estimate this
gate. Use a flat gⱼ = 24000 and measure

    J = E[1{U > T, maxⱼ Bⱼ ≤ 1950} M].                          (52)

For these offsets the complete graph passes (25), so M exists.
For the actual experiment with those offsets, (52) dominates
the contribution to (51) in this upper band. **D can be smaller
than the event in (52)**. Other offsets and bands have their
original costs.

## Result and its limits

There are two finite models with the following properties.

* The distribution of the actual integer responses of **any
  two physical columns jointly**, including every digit and all
  three energies, is the same in both models. This holds even
  with all the fresh masks fixed. Their ungated pair-hit
  probabilities are therefore identical.
* The active raw products are separately uniform field vectors.
  On every affine part the two models have the same total scalar
  rank, the same structural zeros and the same active addresses.
  The distribution seen on any thirteen of fourteen blocks of
  input readings agrees, including the local affine assignments.
* The even model has J > 2⁻¹³². The odd model has J < 2⁻⁶¹⁵.
  The budget in (45) is 2⁻¹³⁸.

Thus even exact pair laws, structural zeros and total rank do
not determine which side of the budget this **restricted
direct-price comparison** occupies. They omit the joint
occurrence of the upper band and the price miss. This rules
out certifying that comparison from just these data over the
indicated class of affine laws.

This is an information limit. The models use original L₂
response arithmetic, the sampler and the table on a prescribed
offset vector. The pre-mask distributions are constructed.
No claim is made that the earlier folds produce either law,
that the offsets follow from the same tape, or that the
original coverage rule would leave these histories unpaid.
The result does not disprove (45), (51) or completeness.

## One shared experiment in each model

Use the physical layout in [StockSource](../StockSource.lean)
and [StockFold](../StockFold.lean). Each position t ∈ [0,1024)
uses one length-128 input in each of 30 rows. In row 0 use the
constant physical vector −8 throughout. This is packable by
taking the logical singletons and the second member of each
packing pair equal to −8 and the first member of each pair
zero. All other rows are zero except the following two.

At raw T₁ indices 5 through 11 take seven independent uniform
2048-word products over the field of order q = 2³²−99. The
base 15808 and length 128 in cells put them in row 16 at
positions [64,960). In row 19 use the products at the same
indices plus 24. Derive these from the **same** field words
of row 16 as follows.

Split [64,960) into fourteen consecutive blocks of 64 positions.
Each block contains four packets of 256 words, each giving
sixteen cells in the stock digit layout. Choose a uniform
fourteen-bit string of the prescribed parity independently
of the field words and the fresh proposal. At each zero bit
copy that block unchanged, and at each one bit interchange
its two 512-word halves. This moves cells by the permutation
flipping bit five of their relative position, keeping all
planes of each word together. Each product of row 19 is a
permutation of its partner in row 16. Each part is linear on
the shared words, of total rank 14336 in either model.

Keep the original fresh masks drawn independently by row,
with a single mask shared across all positions of each row.
They give magnitude at most 31(8 + 16 + 16) = 1240, so every
L₂ trial passes. No passing factor is used. Even and odd
strings are in bijection by flipping any coordinate omitted
from an observation. Two columns together touch at most
eleven bits, checked by [the physical addresses](joint_blocks.py).
The bijection leaves those columns fixed, even at fixed tape
words and fresh masks. It need not fix the event in (52).

## Lower bound with even parity

Choose the all-zero string, of probability 2⁻¹³. Require
the row-19 mask to equal the negative of the row-16 mask.
Each word has a unique support and signs in the truncated
colex family and sign negation preserves the family. Thus
the probability is 2⁻¹²⁹, paid once. These two rows cancel
in every position for every realization of the shared words.

Let S be the signed sum of the row-0 mask and Pᵢ its prefix
through site i. The integer response at i is 8(S−2Pᵢ) by
negacyclic wrap. It has low letter −8. At S = 1 put x = 1−Pᵢ.
The other two squared letters sum to

    f(x) = ((x+8) mod 16 − 8)² + floor((x+8)/16)².

The last quotient is in the balanced range. Use packing weight
wᵢ = 1 for 4 dividing i and 2 elsewhere. Require 890 ≤
∑ᵢ wᵢ f(xᵢ) ≤ 975. Then every Bⱼ is in [1780,1950], every
Rⱼ is at least 30452, and U is at least 501450838336 > T.
Even the original k = 0 one-group profile table at this
response floor with no extra energy gives 533375108640,
above the saturation limit 512000000000. This last check
does not decide coverage.

For an exact lower count restrict the support to [0,126),
whose entire colex interval is present. Start at (0,1)
for (taps used, x). At each of 126 sites take s = −1, 0, 1,
move to (taps + |s|, x−s) and multiply the weight by the
indeterminate to power wᵢ f(x−s). Keep degree at most 975.
The state (31,0) ends with S = 1 and zero charge on the
last two sites. The sum of coefficients in [890,975] is

    N = 3767180783284001493376249463279822775 > 2¹²¹.

The checker uses base 2¹³². At any prefix the number of
signed partial choices with at most 31 taps is smaller
than this base, so the coefficient packing is exact. It
also compares the recursion to exhaustive enumeration on
eight sites.

All 261632 ordered pairs hit. The [row checker](band_rows.py)
certifies M = 252416 with lower and upper counts coinciding,
verifying every x in (25). The event just counted has
probability N / 2²⁷¹ < 2⁻¹⁴⁹. Its contribution after counting
is 252416 N / 2²⁷¹ > 2⁻¹³². The lower bound uses the event
itself and the minimum number of paid hits. It has no slack
from replacing the hit indicator by a smoother function.

## Upper bound with odd parity

On the event in (52) the following deterministic inequality
holds for the two table types, at every integer 0 ≤ l ≤ 28672.
Here V is the corresponding saturated table and
v(l) = V(ceil((25950 + l)/50)).

    v(l) ≤ v(28672) − 34952 (28672 − 22 − l).

The checker verifies each entry. The top values sum to
514676253616. Thus the miss requires

    ∑ₜ (14336 − Lₜ) ≤ 454049.                                  (53)

In particular on **any** block of 64 positions the mean
low energy must exceed 7241. In the odd model select the
first swapped block using only the bit string. One of its
two halves of 32 positions must have mean above 7241.

Fix a half, the bit string and every mask. Reveal the
opposite half of row 16. In the selected half the contribution
from row 19 is now fixed and row 16 uses 512 independent field
words. Compare those to the complete radix-16 grid at cost
(2³²/q)⁵¹² < 2. Under this comparison all 32 cells of 128
logical digits are independent.

The row-16 mask is a unit modulo 16 in the negacyclic ring.
Modulo two its value at 1 is odd and X¹²⁸+1 = (X+1)¹²⁸.
An inverse modulo two lifts by the finite geometric series.
The image of packing contains every even vector since its
two-by-two blocks have determinant of magnitude two. After
unit multiplication and translation, the low outputs on
the grid are uniform on a coset of a subgroup containing
all even vectors. Conditional on their parities their
coordinates are independent uniform letters of the prescribed
parity. No independence of the parities is used.

With β = 89/88, set m(w) to the larger average of β^(w x²)
on the even and odd balanced letters. The integer check gives

    (m(1)³² m(2)⁹⁶ / β⁷²⁴¹)³² < 2⁻⁶³⁵.

Apply Markov before restricting to the upper band. Use a
union over both choices of half and multiply by 512·511
and the grid density. This proves the upper bound on J.
This argument never resamples a shared mask or conditions
the grid comparison on the price miss.

## Implication for unrestricted L3

The missing quantity in (51) concerns the actual distribution
of patterns across blocks and the actual payment gate. An
elimination that keeps each pair separately can lose more
than the entire budget, even if the numerics for each pair
are exact. The loss from counting hits on the explicit event
is a separate factor 252416. In the other direction (53) and
the free-half estimate work as upper bounds whenever their
stated hypotheses are available. To use that improvement
at arbitrary rank requires accounting for the missing
independent coordinates and for the actual upper energies.
No first-passing distribution or continuation changes here.
