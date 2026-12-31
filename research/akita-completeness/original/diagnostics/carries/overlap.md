# Zero high digits still allow conflicting orientations

There are locally packed L3 inputs with **all** the following properties.

* Every high digit is zero. Every one of the eight groups has both
  low and middle mean square at most 21.
* Each half meets every separate price ceiling in [the suffix
  calculation](../routes/b.md), [the response calculation](../routes/e.md)
  and [the new comparison](f.md) for 30 rows.
* At one specified group the low mean in **each cell** is at most 21.
  For one such input the original L3 admission is below .000128.
  Exhaustion exceeds .59 and the cap-40 bill exceeds .9948.
* If we require the cellwise low bound in **every** group, some such
  input has admission below .0091, exhaustion above 2⁻⁵⁴ and bill
  above .636.

In each construction [D](../routes/interface.md) exceeds .66. In
particular the separate bounds do not imply D ≤ .32166. These are
existence proofs for arrays obeying the local digit bounds and layout.
Neither family is asserted to occur under the earlier folds. In fact
the reached mass of **all displayed families together** is less than 2⁻¹²⁶, as proved
below. This is an obstruction to combining particular summaries.

## Construction

Keep columns j with j mod 128 less than 64. Set all other entries
to zero. Use the [packing and addresses](../../columns.md). In every
active cell place independent fair ±14 at the first indicated number
of positions in 16 through 63. This uses equal logical ±7, with
paired differences zero. As in [the earlier construction](../routes/g.md)
the three-digit response values pass the L2 range, and the eight-digit
values are field representatives. Compression and padding are zero.

* Use 48 entries in each of the two middle cells. Use 24 entries in
  each low cell from group 1 and 48 elsewhere for the first construction.
  Use 24 in every low cell for the second. Groups start at
  (448+128a) mod 1024. Exactly half of each group's cells in each
  plane are kept since multiplication by three permutes residues
  modulo 128. Thus the means cost at most 48·196/(2·224).
* Use 48 entries in each of rows 6 through 10 and, where available
  before cell 5712, row 11. This gives 288 entries for the first
  64 columns and 240 for the other 192 kept columns.

The [checker](overlap.py) verifies the prices averaged over all 512
columns. For R alone the direct11 cost is below .015, and for B
alone below .297. Hence G ≥ .985·.703 by independence of the two
halves and the threshold comparison. Reversing the first six masks
then gives D ≥ G−2p where p is admission.

## How much two rotations share

Fix **any** twelve supports of size 31. We sharpen the [shared sign
argument](../routes/g.md#keeping-shared-taps-in-the-pair-calculation).
A kept column with K active entries has 128 rotations, using n
entries at a rotation, with Σ n = 31K. Here n ≤ 310 because two
response cells are zero. For each rotation the 127 other rotations
share k entries apiece with it, for varying k. Crucially **Σ k = 30n**.
This holds for each fixed support tuple since every entry is used
exactly 31 times.

Divide by 14. A hit requires at least 36 or at most −38. Let pₙ
be this probability for n independent signs. For moment order q
equal to 8 or 4 define Hₙ(k) as follows. Take two copies of this test
on n bits. Use k shared bits and independent private bits elsewhere.
Multiply the shared bits of the second test by a vector t of k signs.
First take the joint hit probability over the bits at fixed t. Then
take its Lᵠ norm over t. In particular Hₙ(0) = pₙ².

For actual rotations with counts n,m and overlap k, the Lᵠ norm over
mask signs of the joint hit probability over array bits is at most

    √(Hₙ(k) Hₘ(k)).

Indeed the shared relative signs are independent by the path argument
in the cited proof. Integrating the private bits of each test gives
two functions f,g of the k shared bits. For q independent shared-bit
vectors xᵣ let A(f) = Eₛ ∏ᵣ f(s xᵣ), with coordinatewise multiplication.
The qth joint moment is E A(f) A(g). The two square moments are
Hₙ(k)ᵠ and Hₘ(k)ᵠ. Apply Cauchy.

Let Uₙ be the smaller of Hₙ(n) and
pₙ² + (30n/127) max_{1≤k≤n}(Hₙ(k)−pₙ²)/k. Take zero
when n is zero. Then Σ Hₙ(k) ≤ 127 Uₙ for each rotation. With
weight wₙ = pₙ/(pₙ+127 Uₙ), zero at 0/0, let W count weighted hits
in a column. Write S = E W and V = E W² over column bits given all
masks. S is constant in the signs. The triangle inequality for V
and twice the geometric mean bounded by the sum give

    ‖V‖ᵩ ≤ Σ wₙ²(pₙ+127 Uₙ) = S.

The exact calculation starts from the binomial count for k = n in
[the diagonal calculation](../routes/g.md). If Jₖ(d) counts joint hits
for d negatives in t, its denominator is 2^(2n−k). Making one shared
bit private averages over its relative sign. Thus

    Jₖ₋₁(d) = Jₖ(d) + Jₖ(d+1).

The checker computes the binomial qth moments from these counts and
compares integers after raising to q. If Hₙ(n) already suffices, all
smaller overlaps follow by conditional Jensen. Otherwise it checks
each k against the line through pₙ² with the required slope.
Using only Hₙ(n) fails the proposed prices at n = 89 and 91 for
q = 4 and 8 respectively.

For each (q,K) in the checker a line (an−b)/10⁹ underestimates
pₙ²/(pₙ+127 Uₙ). Thus S ≥ (31Ka−128b)/10⁹. Sum over columns and
write s = Σ S, v = Σ V. At fixed masks the probability over independent
array bits that all pass is at most

    exp(−Σ S²/V) ≤ exp(−s²/v).

This follows from Cauchy on each column's hit indicator and then
on the sum, omitting zero terms. Since ‖v‖ᵩ ≤ s, maximizing
xᵠ exp(−x) bounds the mean admission by (q/(e s))ᵠ. The two lower
bounds on s are 9.032169048 and 4.770642944 respectively. The
calculation averages the **same** mask signs in all columns. Some
fixed array in each family achieves the corresponding upper bound
on admission. Apply [failure and bill_eq](../../RetainedBudget.lean).

## Matching the single-column mean estimates as well

A fixed layout can put the same physical column above the [mean
hinge](h.md) in every sample. Instead use either parity of ⌊j/8⌋
as the kept set. Use each with probability one half. This is an
abstract law on local arrays. For the capped low cells, place 24
entries even in discarded columns. Ignore those columns in the
joint hit count, since passage requires success in the kept ones.
The checker computes the count and prices separately on both sides.
Each side has a fixed array satisfying the given bounds.

* With one group capped per cell, admission is below .000236 and
  exhaustion exceeds .38 on each side.
* With every group capped per cell, admission is below .01375,
  exhaustion exceeds 2⁻⁸² and the bill exceeds .45 on each side.

The suffix scheduled price is below .776 on either side and the
other quoted price ceilings still hold. In both mixtures D exceeds
.66, all group means for low and middle are 21, and every low and
middle cell has **expected** mean 21. In the second mixture every
low cell even has deterministic mean 21. Each physical column has
expected positive part above 13440 for the combined middle and
high energy equal to (18816−13440)/2 = 2688. All higher hinges in
h vanish. Thus even the single-column hinge estimates and low cell
energy bounds for full coverage do not suffice. This comparison
uses only the specified numerical summaries. It makes no claim
to match the conditional law of individual digits.

## A uniform bound under the actual folds

For any fixed nonzero request, the reached mass with at least 81%
of **unweighted** raw low digits in {0,7,−7} in **every** group
is below 2⁻¹²⁶. Both families satisfy this condition. For zero
coefficients the constructed families are impossible since they
contain nonzero entries.

Choose a nonzero fixed X₁ row t below 60 after root passage. Include
the [root exception](../routes/paired.md#obtaining-one-active-group)
at cost 2⁻¹²⁸/.996. Split the corresponding group into two segments
of 64 cells, each using one L2 mask. At least one segment reaches
81%. At fixed earlier history and all other fresh masks let α be
the fraction of words giving at least 81% in this alphabet on that
segment, using the extended low digit.

Two qualifying words have at least 62% of raw sites with difference
in {0,±7,±2} modulo 16. The common translation cancels. For **any**
distinct pair the [product image](../routes/paired.md#bounding-the-exceptional-pairs)
on the full grid contains 8R in each cell. Conditional on a coset
the residues are independent choices between two antipodes per
site. The difference alphabet contains no antipodal pair. Thus the
grid chance for a fixed pair is bounded by the lower binomial tail
through 38% at 8192 fair trials. Even after multiplying by
(2³²/4294967197)²⁰⁴⁸ the bound is below 2⁻³⁴⁰.

The diagonal costs 2⁻¹²⁹α. The off-diagonal upper bound sees only
the single T₁ product before L1 selection. Drop the L1 pass indicator
on this term, using the full setup marginal. With earlier stops
charged zero, (E α)² ≤ E α² ≤ 2⁻¹²⁹ E α + 2⁻³⁴⁰. Hence E α is
at most 2⁻¹²⁹ + 2⁻¹⁷⁰. Charge twice this divided by .995 for both
segments and L2 first passing. This works for any rank. It also
allows a common per-site translation of the alphabet chosen before
the varied word, since the differences are unchanged. It does not
exclude other ways of concentrating the two planes in the same
physical columns as large suffix entries.

Run `python3 -I -B overlap.py`. These are written proofs with exact
numerical checks. No hypothesis of the final budget has been removed.
