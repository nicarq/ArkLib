# Why a uniform sign estimate at maximal rank cannot replace the earlier law

For [(75)](sign_carry.md) consider the following **stronger** method.
Fix any packed input at the start of L₂ and an endpoint. Use the
real 30 colex words, the exact [energy equations](sign_energy.md),
all carries and a jointly uniform projection onto the 300 images.
Try to pay for simultaneous direct and window price misses with the
minimum graph count, merely requiring maximum sign rank and large
window ranks. This method cannot work.

There exists such a packed array at endpoint zero for which, with
probability **greater than 2⁻¹³⁷** over the fresh masks and images,
all the following hold together.

* L₂ passes. The binary energy rank is 929. Every long group has
  window rank at least 61 and each short group at least 31.
* The direct price U and the [unconstrained window price](window_gram.md)
  P exceed T. The one-group primary profile at k = 0 saturates.
* The graph is feasible. Even the cheapest graph would count at
  least 41664 ordered hits **if payment is required**.

This is a lower bound on a relaxation, before imposing coverage,
q₀ or the earlier exclusions. Its weighted cost exceeds 2⁻¹²².
We give the packed array independently of setup. We do **not**
assert that the two earlier folds generate it. In fact the earlier
law bounds the probability of this whole family by less than 2⁻³¹⁹.
This result rejects a proposed shortcut. It neither disproves (75)
nor implies a lower bound on honest failure.

## Constructing the packed input

Use [Stock.pack and Stock.response](../StockSource.lean). Each of
30 rows contains 1024 integer polynomials of length 128. Use row 25
as the reference. Put the zero cell at position zero in every row,
so Stock.openingTrace at the zero endpoint vanishes. Keep the last
832 positions of row 29 zero. The following position sets partition
the other 1023 positions.

* Let J contain the columns 64k+i for 0 ≤ k < 8 and 1 ≤ i ≤ 29.
  Use the 464 positions t with 3t mod 512 in J, in increasing order.
  Assign 16 to each other row r in the order 29,0,…,24,26,27,28.
  At each such position use the pair (a,b) from the corresponding
  entry of `_PAIRS` in [the checker](affine_pressure.py). The
  reference row is the all−8 vector plus the coordinate unit at b,
  and row r is the unit at a. All other rows vanish there. The all−8
  vector packs logical −8 on multiples of four and the second half,
  zero elsewhere. The modifications use singleton sites of pack.
* In each group take the first available positions after its first
  three, one in a short group and four in a long group. These 30
  positions use the reference row alone. Pick its cells as in
  `_anchor` below.
* At the remaining 529 positions, independently fill the available
  rows with packed vectors of 128 fair logical bits. This randomness
  is only for existence. The first 192 positions include at least
  80 such trials with row 29 available.

Every fresh mask tuple passes. In a random cell the entries have
magnitude at most two, so the maximum possible response magnitude
is 1860. On the other cells the bound is smaller. The image map
from a free setup is onto in each band. The first reference-only
cell is the pack of logical coordinate unit 1, a unit by
[short injectivity](../universal/grouped.md). Correct the reference
output there after setting one monomial pivot per other row on
the 464 positions. Bands have disjoint readings. Thus one shared
uniform tape in this relaxation gives all 38400 image words uniform.
This argument concerns a free tape with the packed array given.
Conditioning the original tape on that array would require a
separate proof.

## Price comparison

Require the single reference mask word `_WORD`, costing 2⁻¹²⁹.
Its taps are the six adjacent pairs in [the dense fixture](dense.py)
and 36 through 52. Negate odd tap indices 1 through 13 in support
order starting at zero. Its output on the all−8 vector has low and
middle energies 14336 and 12371. The two monomial changes affect
at most 62 sites by one unit each, counting multiplicity. Each change
costs at most 15 in either unweighted digit square, even at a carry.
At the 224 columns j with j and j−1 in J both low and both middle
cells qualify, so

    Rⱼ ≥ 2(14336 + 12371 − 2·62·2·15) = 45974.

In particular all distinct pairs there hit. Substituting just this
lower bound at these columns, zero elsewhere and no offset, already
gives a primary profile above 512·10⁹ in the integer rate check.

For P, in each of the four classes shift the reference output of
the all−8 vector to −128 coordinatewise. This is one common shift
per coordinate and class, as permitted in the unconstrained Gram
estimate. The perturbations have magnitude at most two, so all these
middle digits equal −8. Use m = 28672 on the 224 columns and zero
elsewhere. The true shifted vector dominates it, hence it meets
both the individual and Gram bounds for every bin width. With
l = 9856 the low penalty vanishes. Dropping the nonnegative high
cap gives a lower bound on both P and U by the sum of Vⱼ(gⱼ+772)
on the 224 columns. This argument concerns the original P in (69).
It need not hold after intersecting with exact shift constraints.

On the complete image digit grid let g be the actual rounded offset
including the bit allowance. Require that the last sum exceed T,
the sum of Vⱼ(gⱼ+588) over all columns be at most T, all gⱼ ≤ 600
and gⱼ ≥ 320 on the 224 columns. The two means rounded down are
659554178274 and 347597046977. The [integer check](affine_pressure.py)
uses exact variances of sums on independent grid columns, Chebyshev
for the two sums and exact tails for the two ranges. Charging the
full density (2³²/q)³⁸⁴⁰⁰ on the union of failures gives probability
below 0.001671. Thus the joint test passes with probability > 0.99.
No field digit independence on the true tape was assumed.

The complete graph now passes the [ten tests](band_rows.md).
At 1163 through 1167 use one price at argument at most 1767 and
511 at most 604. At 1167 each omitted marked column costs at least
the cheaper table at 1487, hence at most 38 can be omitted per row,
including the diagonal. Thus even the minimum costs at least
224(224−38) if required.

## Probability of maximal sign rank

The [binary rows](sign_energy.md) always annihilate global reversal.
The 30 reference-only positions force any kernel vector to be constant
on the 31 reference taps. In fact the rows from packing single
logical units and sums of two have rank 30. Take the first successive
rank increases in that order. The same checker verifies that the
reference convolution of random packed bits projected to every fourth
site has rank 32. These are small fixed binary eliminations.

Subtract the kernel vector's reference bit globally, leaving zero
on the reference row. Restrict the other 29 supports to subsets
of 0,…,125. This costs a factor (binom(126,31) / 2⁹⁸)²⁹ > 1/64.
On this event the subsets are independent uniform. The remaining
sign bits are unrestricted.

At a sparse position assigned to r, tap i of its mask contributes
to the energy equation exactly if

    i + a = 0 mod 4,     i + a − b mod 128 belongs to the reference support.

Indeed only a collision with the reference monomial gives even
total parity at the shifted site. Within a row the four groups of
four equations involve separate phases. For each nonempty XOR of
a group's equations let h be its weight on the 126 available sites.
Its chance of vanishing on the actual support is
binom(126−h,31) / binom(126,31). A loss of d row ranks gives
2ᵈ−1 ≥ d vanishing combinations. Sum these probabilities over
the four groups and 29 rows. By Markov at 71, plus a hypergeometric
union bound for 16 or more taps in one phase, the loss probability
is below 0.588. On the rest, every phase has ≤15 taps and the
kernel after the sparse tests has dimension at most 899−464+70 = 505.

### The fresh binary cells

Fix one remaining nonzero kernel candidate. At a free position,
form the sum of only its indicated tap contributions at the 32
sites of weight one, modulo two. Let d be the rank of this map
in the non-reference random input bits. If its output is nonzero,
the independent projected reference convolution makes the test
bit fair. Otherwise it vanishes. Thus the probability the equation
holds is (1+2⁻ᵈ)/2. This formula also holds at d = 0.

For a single nonempty phase of indicated taps, write v for the
length-32 binary vector of indicators. In the ring with a = X+1
and a³² = 0 put e = 32−ordₐ(v). The eight input singletons of
the opposite phase give four consecutive cyclic shifts and the
same four shifted by 16. Their span has dimension

    min(4,e) + min(4,max(e−16,0)).

Indeed multiplication by v has kernel (aᵉ). Up to a common unit
the two blocks span the monomials of degrees 0…3 and 16…19 since
1+X¹⁶ = a¹⁶. For the next counts take d on rows other than the
reference and row 29, so it lower bounds the rank at all 529 trials.

* For d ≥ 6 use all 2⁵⁰⁵ candidates.
* At d ≤ 5 each e ≤ 17. Equality 17 forces (1+X¹⁶)v to be the
  all-ones vector, requiring 16 taps. Otherwise v is periodic
  with period 16. At most 15 complete pairs fit per row, giving
  at most 2^(28·15+31) candidates allowing arbitrary row 29.
* At d ≤ 3 each v has period dividing four. Each complete orbit
  uses eight sites. There are at most three per row, giving
  at most 2^(28·3+31) candidates.
* For d = 0 only row 29 can remain. On its first 80 available
  trials use at most 2³¹ candidates of rank at least four and
  at most 2³ of positive rank below four.

Independence across the free positions and a union bound give
failure probability at most

    2⁵⁰⁵ (65/128)⁵²⁹ + 2⁴⁵¹ (17/32)⁵²⁹ + 2¹¹⁵ (3/4)⁵²⁹
      + 2³¹ (17/32)⁸⁰ + 2³ (3/4)⁸⁰ < 0.001.

For window rank, use the first 31 or 61 free terminal positions
in each group. One fresh logical bit vector maps invertibly over
the rationals by packing and nonzero mask multiplication. The chance
of falling into a previous span of dimension ≤60 is at most 2⁻⁶⁸
by projecting an affine subspace to its pivots. Scan forward as
in [the rank bound](offset_structure.md). The joint loss is below
2⁻⁵⁸. This scan does not condition on success of the binary tests.

Averaging the two rank estimates over the design proves existence
of a fixed array with the stated joint probability, since

    2⁻¹²⁹ · (1/64) · (1−0.6) · (1−0.002) · 0.99 > 2⁻¹³⁷.

The same averaging gives a fixed image realization with that lower
bound over masks alone. Run `python3 -B diagnostics/affine_pressure.py`.
A seeded realization gives rank 929, global window rank 128 modulo
257 and minimum marked R of 49776. The example checks the construction.
The probability proof does not rely on a sample frequency.

## What the original prior removes

Every member of this family prescribes the same nonzero packed
cell in row 25 at t = 1. It is in T₁ product 76. The
[128-word marginal](../universal/marginal.md) applies for every
request. Structural zeros cannot match. Otherwise the cell costs at
most (2³²/q)¹²⁸ 16⁻¹²⁸ outside the common 2⁻³²⁰ exception, since
pack is injective on logical digits. Thus the family itself has
earlier probability below 2⁻³¹⁹. This is why a proof for (75) must
integrate sign cost with earlier structural information. No additional
exclusion or change to downstream accounting is made here.
