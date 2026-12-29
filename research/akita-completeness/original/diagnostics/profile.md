# A response test before the remaining image readings

Keep the [uncovered set and equation (2)](shift_budget.md). On a passing
earlier part h, the first six rows of X₃ and its opening are known.
The setup still has its actual conditional affine law. Let a,b denote
the first and last six fresh L3 masks. Write Rᵢ(a), Yᵢ(b) for their
signed contributions at physical coordinate i. All 128 rotations are
kept separately. Use one weight 0 ≤ w(a) ≤ 1 for all 65,536 coordinates.
For instance take the [grid predictor](fractional.md) at a cutoff below
one. Let g be its mean weight.

## Move the integration over a before the suffix bound

For I = [−528,495] and every integer 0 ≤ s ≤ 2976 put

    Hᵢ(s) = E_a w(a) (1{Rᵢ+s outside I} + 1{Rᵢ−s outside I})/2.

The number 2976 is 6 × 31 × 16. Complementing all 31 low sign bits
of each b word is a bijection and negates Yᵢ. The rank bits are
unchanged. [Stock.masks](../StockSampler.lean) uses the unfiltered
words at level three. The response in [Stock.response](../StockSource.lean)
is linear in the masks. Thus E_b Hᵢ(|Yᵢ|) is exactly the weighted
overflow probability at this coordinate. This argument even works
for weights that distinguish a from its global negation.

For nonnegative coefficients cᵢₖ choose polynomials such that

    Hᵢ(s) ≤ ∑ₖ cᵢₖ (s/256)^(2k).

Any proposed fit can be completed by adding its largest positive
residual over all integer s to the constant. The fit need not be
optimal. It is essential to check the **weighted** distribution at each
rotation. At a fixed column the colex support distribution is not
invariant under cyclic translation.

## A uniform suffix moment bound

Let Vⱼ be the energy of the last six rows in column j. Its bits may
be bounded by 224 wherever present. For i in column j define p = .246,

    B₀(V) = 1,
    Bₖ(V) = p V/256² [(2k−1) Bₖ₋₁(V)
              + binom(2k−1,3) (1−3p)/256 · Bₖ₋₂(V)].

Omit the second term for k = 1. Then for all k ≥ 0

    E_b (Yᵢ/256)^(2k) ≤ Bₖ(Vⱼ).

Here is a coefficientwise proof. Within one mask every t prescribed
positions are included with probability at most pᵗ by the
[colex count](../l3/shape.md#the-truncated-support). Different mask
words are independent. Averaging signs and expanding the product in
cosh−1, which has nonnegative coefficients, bounds the moment series
by the product of 1+p(cosh(vz)−1) over all signed letters v. For each
factor a coefficientwise upper bound is

    exp(p v² z²/2 + p(1−3p) v⁴ z⁴/24).

The constants, quadratics and quartics agree. For degree six the
required inequality is 15p²(1−2p) ≥ p. For degree eight and above
the quadratic exponential alone suffices since 105p³ ≥ 1 and the
ratio increases by (2k+1)p from degree 2k to 2k+2. Now use
∑ v⁴ ≤ 256 Vⱼ, replace z by z/256 and differentiate the resulting
series. Multiplying its coefficient at 2k by (2k)! gives exactly Bₖ.
Each Bₖ is a polynomial with nonnegative coefficients, hence is
increasing and convex on the nonnegative half line.

Consequently, for every completion of the tape,

    U ≥ g − ∑ⱼ Cⱼ(Vⱼ),   Cⱼ(v) = ∑_{i in j} ∑ₖ cᵢₖ Bₖ(v).

This eliminates the need to bound the joint distribution of selected
overflows across the 12 masks. No new independence of coordinates or
compression bits is needed. The scalar count and coefficient arguments
are written proofs. [Overflow.profile_bound](../OverflowLaw.lean) proves
the implication from a paired pointwise majorant and its moment bounds
to this saving, with an arbitrary bijection on b. It does not itself
prove the colex calculation.

## Keeping joint affine constraints at deficient rank

On h, each image word is an affine reading. Put all deterministic
words in the fixed energy, at their actual values. For the others
choose any finite list of sets of readings, each independent on the
remaining translation space, that covers every nonconstant word.
Repeated sets are allowed. Singletons always work. A zero-dimensional
space needs only one empty set. Never substitute independent digits
for two dependent words inside a set.

For column j let μⱼ be its fixed suffix energy bound plus the sum of
21.5 times each variable letter's packing weight d (one or two).
A word gives one letter in each of eight consecutive planes. Use the
actual address in [the layout](../columns.md). If a word occurs in a
fraction π of the sets and its letter is u, give set t the energy

    Vⱼₜ = max(0, μⱼ + ∑_{included words in j} d (u²−21.5)/π).

The center 21.5 is convenient but arbitrary. Before clipping, the
average over t restores every **actual** square with its original
weight. Convexity and monotonicity give ∑ Cⱼ(Vⱼ) ≤ E_t ∑ Cⱼ(Vⱼₜ).
This use of the joint rank keeps the size of each omitted fluctuation
proportional to its allocation. It avoids putting every omitted word
at its maximum on all eight planes. If only a subset of variable words
is covered, the others can still be charged at a deterministic cap.

[Overflow.split_profile and equation_two_of_profiles](../OverflowLaw.lean)
transfer that pointwise allocation to the **uncapped** mean of the
deficits of g−∑ Cⱼ(Vⱼₜ). They retain the original uncovered predicate
and fresh pass indicators. Clipping every individual deficit to one
before averaging can invalidate Jensen. Alternatively, the exact
price is at most one and vanishes if all the allocated sums are at
most g−1/40. One can therefore pay the probability of their union.

For each t, surjectivity gives uniform independent words on its
selected coordinates. Enlarge them to the 32-bit grid at density
cost (2³²/q) to the number of selected words. Now the eight planes
are independent as well. The joint calculation becomes a product
of one-column generating functions. The sets t need **no** joint
independence. At rank zero the calculation directly uses the known
suffix bound, charging any remaining deficit to h.

The unresolved estimate is the average over earlier h of these
prices, with their original masses, at most 2.4542 × 2⁻¹³⁶. Use the
best valid bound on each part, retaining the exact D wherever needed.
The derivation removes a separate hypothesis on the law of unrevealed
image values given h. It gives no uniform bound on the distribution
of Hᵢ or of usable independent sets in the earlier folds. L4–L6 and
the original first-passing law have not changed.

## Which finite tables can pay for the true mask law?

For analysis take the uniform law over **all** ordered tables γ of N
first halves. For each entry aᵢ give equal mass to aᵢ and its sign
reverse. The density at a relative to the original uniform law is

    Ωγ(a) = |Half|/(2N) ∑ᵢ (1{aᵢ = a} + 1{−aᵢ = a}).

The mean of this density is exactly one at every a. Indeed each slot
is uniform and sign reversal is a permutation. Any deletions or
fractional selections, even after seeing the entire table and setup,
give weights 0 ≤ Wγ(a) ≤ Ωγ(a), hence Eγ Wγ(a) ≤ 1. A single table
can have density much larger than one. Its saving by itself gives no
such lower bound on U. [Overflow.occupancy_mean and
occupancy_bound](../OverflowLaw.lean) check the unsymmetrized identity
and domination. Apply the identity at a and −a to obtain the paired
version.

Choose a credit sγ in [0,.037] on h. Give zero credit and use Wγ = 0
when no certificate is available. For a proposed positive credit run
the profile calculation using the table law with its selected entries.
The paired count calculation is linear in the weights and needs no
upper bound on the individual density. Accept the credit only if the
conditional probability that **any** allocated cost exceeds g−sγ is
at most 2⁻¹⁴⁸. Outside this exception keep the selected weights. On the
exception delete the table and set loss ℓγ = sγ. Else set ℓγ = 0.
Then on every completed history

    sγ − ℓγ ≤ E_a Wγ(a)(1−M(a)),
    D ≤ (1 − 40 Eγ sγ)₊ + 40 Eγ ℓγ.

The second inequality follows by averaging the first before clipping.
[Overflow.batch_saving, table_credit and equation_two_of_tables](../OverflowLaw.lean)
prove this transfer and the final addition under their stated
hypotheses. The conditional mean of the loss term including its factor
40 is at most 40 · .037 · 2⁻¹⁴⁸ ≤ 2⁻¹⁴⁴ by the eligibility rule.
The earlier parts have total mass at most one. This leaves exactly
one sufficient earlier estimate, for each original input and query,

    E_h [S 1{uncovered} (1 − 40 Eγ sγ(h))₊] ≤ 2.45 · 2⁻¹³⁶.    (3)

Here h includes the fresh L2 mask and point. S is the product of fresh
pass indicators. The choice of credit precedes the remaining image
readings. No history is removed on a failed test. The two allowances
sum to 2.45390625 · 2⁻¹³⁶, within (2). In particular .030 credit on
five sixths of the tables or .037 on 25/37 suffices to give zero
earlier charge on h. A small fraction of poor tables need not be
priced at unit cost. This removes the need to certify a uniform
histogram over all first masks or to prove a 136-bit tail over tables.
It does **not** bound the mass of earlier parts with inadequate mean
credit. That is a sufficient obstruction for this approach, without
implying that the true price is positive on those parts.

## Reproducible calculation on the paired-maximum obstruction

Run `python3 -B replay.py /tmp/akita-l3-profile --section response_profile`
from the original directory using a fresh destination. Use the
[earlier affine slice and modified L2 mask](fractional.md), at the
zero L2 point. The lift leaves 38,400 jointly free image words.
The full-rank calculation integrates all of them. To test rank loss,
partition the words into t equal sets so each set contains 32n/t
single and 96n/t double letters for each group of eight columns,
with n = 4 in columns 80 through 239 and 5 elsewhere. Any joint law
uniform on each set suffices. For example match corresponding indices
across the sets and fix arbitrary differences from the first set.
This gives rank 38,400/t, including perfectly repeated words at zero
differences. These refinements are examples constructed on the free
slice. The calculation does not assert that every rank of the same
size admits this partition. Rank zero below fixes the seeded lift.

* [The table generator](response_profile.cpp) uses eight streams of
  mt19937_64 with seeds seed through seed+7. It reranks each support.
  Each table has N = 262,144 entries before adding the opposite signs.
  Select P ≤ 5/8 using [the response predictor](fractional.md).
  Predictor accuracy has no role in the inequality.
* For each coordinate the histogram of selected magnitudes yields
  integer 4N Hᵢ(s). Check the counting formula exhaustively for single
  letters 0 through 559 and shifts 0 through 528, including zero and
  both asymmetric boundaries. Check every selected magnitude is in
  range. At s = 529 impose the full selected mass. Monotonicity then
  covers larger shifts. A floating point fit proposes eight nonnegative
  coefficients through degree 14. Round in units 1/(4N · 2²⁸) = 2⁻⁴⁸.
  Evaluate by integer Horner steps rounding down, repair the constant
  by the maximum shortfall and recheck every inequality. Only then
  sum the coefficients over rotations.
* [The numerical bound](response_profile.py) uses the exact recurrence
  with common denominator (500 · 65536)⁷. In this balanced partition
  the allocated energy equals the fixed bound plus t times the
  selected square sum. Use the [integer digit counts](shift_budget.md)
  for each column, rounding the square sum up to the end of its
  16-wide bin. Omit bins of mass below 2⁻¹⁷⁰ and add the exact sum
  of all omitted probabilities. Round each column cost up to an
  integer Aⱼ in units 2⁻²². For L = 1+1/k bound the exception by

      t (2³²/q)^(38400/t) [∑ⱼ omittedⱼ +
        ∏ⱼ E_grid(1{keptⱼ} L^Aⱼ) / L^floor((g−sγ)2²²)].

  This is Markov on the retained grid and a union bound elsewhere.
  Powers and products in the numerator round up at 208 fractional
  bits. The denominator rounds down. For rank zero use the actual
  image energies and still cap the compression bits. All calculations
  here concern the fixed tables only.

Each tail entry b means an upper bound of 2⁻ᵇ at the stated credit.
The last column is a lower bound on the table saving, before any cap.

| Seed | Selected | t=1, k=256, .037 | t=2, k=512, .030 | t=4, k=768, .025 | t=4, k=768, .017 | Seeded rank zero |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7142 | 34361 | 158 | 154 | 94 | 156 | .052788 |
| 20260 | 34408 | 158 | 152 | 92 | 155 | .052645 |
| 97170 | 34416 | 158 | 153 | 93 | 155 | .052739 |

At quarter rank the test pays .017 and is inconclusive at .025.
Even universal .017 credit alone would leave .32 in (3). Conversely
the full and half rank rates would suffice at the fractions given
above. Three deterministic tables do not establish either fraction.
The previous bound for the paired maximum concerned the true mask
law. No comparison of their optimal true savings follows from this
table. To proceed, bound the mean credit over masks on earlier parts
of nonnegligible mass, retaining their actual joint constraints where
a balanced partition is too expensive. Further seeded successes alone
cannot prove (3).

## Keep entire groups when the joint constraints allow it

One can often use two different partitions of exactly the same
rank-deficient law. Match groups of four eight-column blocks with
the same n, then fix arbitrary differences between corresponding
words of the four blocks. There are 20 blocks with n = 4 and 44 with
n = 5. Each matched tuple retains one free field word. This gives
rank 9,600. It admits both of the following projections.

* Give one block of each quartet to each set. No column is split.
* Color corresponding words cyclically across the four blocks,
  varying the start color equally often within singles and doubles
  of every product. This gives the balanced t = 4 construction above.

For the first choice it suffices that **within each set** all readings
are independent, with no constraint between sets. Let Fᵣ be the
product of the retained factors 1{keptⱼ} L^Aⱼ in set r. Let Bᵣ > 0
upper bound E Fᵣ by its grid calculation with that set's density cost.
For T = floor((g−sγ)2²²) an exception on retained bins implies
∏ Fᵣ ≥ Lᵀ. Thus its probability is at most

    (∏ Bᵣ / Lᵀ)^(1/4).

Indeed, on this event the arithmetic mean of Fᵣ/Bᵣ is at least the
reciprocal of this bound by AM–GM. The expected arithmetic mean is
at most one. This argument also works for other counts of sets.
Here the numerator is the same product as on the full grid with
density ρ³⁸⁴⁰⁰. The omitted-bin probabilities are added **outside**
the fourth root. The checker uses the full density even there, and
subtracts one bit from the smaller of the two bit bounds. No floating
point root is taken.

[Overflow.mean_of_product and equation_two_of_projections](../OverflowLaw.lean)
verify a general version of this step. Use each factor scaled to
2⁻¹⁴⁸ Fᵣ/Bᵣ plus the common omitted-bin indicator, when both charges
are at most 2⁻¹⁴⁸. Their expectations are at most 2⁻¹⁴⁷. On exceptions
the product is at least one. Delete the table weights there. This
discharges the aggregate loss premise given the separate projection
bounds and pointwise alternatives. Only the mean credit premise (3)
then remains. At arbitrary rank one can also keep the original
allocation, or zero credit when neither method qualifies.

On the same three tables restrict P to at most 1/2. The first
calculation uses k = 480 and the second uses k = 100. Both use
N = 262,144. The whole-group projection reaches the target on the
same joint law where the within-column split misses it.

| Seed | Selected | Balanced .025 bits | Whole groups .0255 bits |
| ---: | ---: | ---: | ---: |
| 7142 | 24079 | 117 | 154 |
| 20260 | 24054 | 114 | 151 |
| 97170 | 24128 | 115 | 152 |

Separately, increase N to 1,048,576 on seed 7142 at the same cutoff
and use k = 450. Round aggregate coefficients up to 2⁻⁴⁸. The balanced
test selects 96,462 entries and qualifies at .02525 with 155 bits.
This works even when repetitions are **within** a column, provided
each balanced set is jointly free. It gives no guarantee at every
rank-9,600 projection. For the original stock law, use a table size
chosen on h or a valid mixture of bounds.

The reduced control enumerates all 307 affine supports on four binary
readings. For each partition of the nonconstant readings into jointly
free sets and each positive count threshold it compares the true tail
to the product bound at L = 2. All 3,524 comparisons passed. Treating
the sets as independent would understate the tail in nine comparisons.

## Replace mean credit by counting qualifying tables

This improves (3) when the test has headroom. No near-unit frequency
of successful tables is required at high credit. **It remains necessary
to lower bound their frequency**, including for structured requests.
Here is the sharper sufficient estimate.

Fix an earlier part h. For a completed x write

    vₓ(a) = ((1−Mₓ(a))₊ + (1−Mₓ(−a))₊)/2.

Then 0 ≤ vₓ ≤ 1 and E_a vₓ = Uₓ. On every table passing the test at
saving s, outside its own setup exception,

    ∑ᵢ vₓ(aᵢ) ≥ Ns ≥ m,    m = floor(Ns).

Indeed the selected linear saving is a lower bound on the empirical
mean of the positive parts, even with a choice of weights depending
on the table. All masks in this calculation use the same completed
setup. The uniform table entries are independent for analysis only.

For a desired u in [0,1/40] and any b ≥ 0 put

    R = (1+b u)^N / (1+b)^m.

If Uₓ < u then the fraction of all tables with sum at least m is at
most R. For each 0 ≤ v ≤ 1 use (1+b)^v ≤ 1+bv. The product of these
linear factors has expectation (1+b Uₓ)^N by independence, and on
the event is at least (1+b)^m. This argument avoids any assumption
on independence between the 65,536 coordinates.

Suppose a fraction p ≥ 2R qualify, where qualification is decided on
h **before** revealing the remaining setup. Take density 1/p on these
tables and zero elsewhere. If Uₓ < u then at least half of the
qualifying tables must have an exception at x. Let Lₓ be the fraction
of qualifying tables with that exception. Hence

    Dₓ ≤ (1−40u)₊ + 2 Lₓ.

Each qualifying table has conditional exception probability at most
2⁻¹⁴⁸ on h. Therefore E[Lₓ | h] ≤ 2⁻¹⁴⁸, even if all the exceptions
coincide. There is **no** factor 1/p in this bound. An exception bound
only on average over all tables without the qualification predicate
would not suffice. With arbitrary setup rank the eligibility test can
always revert to u = 0. Such parts pay their entire passing mass.

[Overflow.tilted_sum and scarce_tables](../OverflowLaw.lean) verify the
product comparison for any bounded benefit, allowing an arbitrary
density of mean one bounded by a cap with 2 cap R ≤ 1. The proof uses
the original [mean_mul_prod](../First.lean). Overflow.paired_benefit and
certificate_price instantiate the benefit for the original masks and
an arbitrary permutation. Overflow.cell_bound integrates each loss
over its own part. Overflow.equation_two_of_certificates checks the
addition on the original History, under eligibility and the bound

    E_h [S 1{uncovered} (1−40u(h))₊] ≤ 2.45 · 2⁻¹³⁶.          (4)

Here and in (3) the average uses the original mass, including S once.
The reserve now used is just 2⁻¹⁴⁷. No change to the downstream law is
involved. The pointwise stock histogram calculation and the affine
probability certificates remain written arguments with integer checks.
Lean verifies the conditional transfer, including the concentration
step. It does not assert that a given population meets (4).

[The arithmetic check](certificate_frequency.py) uses integers with
b = 1/d and u = 1/40. Each last entry f satisfies

    2 d^m (40d+1)^N ≤ f (d+1)^m (40d)^N.

| Table saving s | N | m | d | Sufficient fraction f |
| ---: | ---: | ---: | ---: | ---: |
| .037 | 262144 | 9699 | 2 | 2⁻⁹⁷⁴ |
| .030 | 262144 | 7864 | 5 | 2⁻¹⁸¹ |
| .0255 | 262144 | 6684 | 50 | .534 |
| .02525 | 1048576 | 26476 | 100 | .527 |
| .050 | 262144 | 13107 | 1 | 2⁻³⁷⁶⁷ |

The last row uses zero exception at a fixed point. This route needs no
.037 cap on s. The dyadic entries are the smallest sufficient powers
of two at these parameters by this comparison. The decimal entries
are rounded up in thousandths. The script also exhausts 324 bounded
four-letter experiments, including pairing and deterministic laws.
Run `python3 -B replay.py /tmp/akita-frequency --section certificate_frequency`.

### The remaining obstruction

At N = 262,144 the table law has 2^(774N) equiprobable outcomes, since
each of the six words has 129 bits. Even counting three distinct
successful tables gives only 3 · 2^(−774N). The tests above leave a
large gap even at full rank. Pseudorandom seeds do not certify a
population frequency. On the positive side, full rank now permits
a factor 2⁹⁷⁴ in the density used to construct successful tables.
A counting proof can, for example, map every table to a qualifying
one with at most 2⁹⁷⁴ preimages. At balanced half rank the corresponding
limit is 2¹⁸¹. A proof using (3) would need much tighter control.

The next target is the distribution of **conditional response
histograms under the first six masks**. Bound how many tables fail
a collection of fixed polynomial inequalities chosen on h. Equivalently
construct a bounded-density law of tables on which those inequalities
hold. Keep the affine projection calculation for each such histogram.
Use full groups where their joint projections permit it, and the
centered word allocation otherwise. For h where the count is too
small, the earlier integral (4) still needs a bound. A universal
statement on arbitrary further refinements cannot resolve it, as
[the forced observation](forced.md) already has D = 1. Its probability
is far too small to refute completeness. No bound in this note shows
failure of the protocol.
