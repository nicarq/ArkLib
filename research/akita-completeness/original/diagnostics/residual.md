# The prior in (18)

Fix the very same request, shared tape, three proposals, pass flags
and coverage indicator as in [equation (18)](relations.md#what-still-has-to-be-proved).
Put D = 512 · 10⁹, T = 39D/40, and p(x) = min(1,(40x−39)₊).
Write B = 2.45 · 2⁻¹³⁶ − 2⁻¹⁶⁰. The goal is E[1{passing, uncovered}
p(A(H)/D)] < B. This is a condition on the profile price itself.
A smaller grouped price cannot prove this particular inequality.

## Integrating the omitted image readings

This step eliminates a conditional tail assumption on the clipped
part of the images, without requiring any minimum rank. Its quality
depends on the available projections. The remaining inequality
is on data available through X₂. Use any fixed choice of the
comparison in [the joint test](relations.md#a-joint-energy-test-at-any-rank).
For the numerical tests below take k = 0, one primary group and no
wrap cost. This choice keeps all three response digits in H and does
not require a low digit pivot. K = 8(1024+178) for this choice.

On the affine exposure through X₂, retain the proposed L₂ point
and mask. Choose the primary independent image readings as before.
For every other scalar word of a T₂ product, the contribution to H
of a digit x with packing weight w is w(x²−43/2)₊. Include constant
readings at their **actual** excess in h. If desired expose more
affine readings and substitute their actual excesses. Keep their
true probabilities. Bound the bit cells by 224 where present. Thus

    Hⱼ ≤ hⱼ + eⱼ,

where h includes all other charges and e contains just the remaining
nonconstant excesses. The same reasoning works with primary image
halves since the two half energies are averaged after doubling the
weights. No admissibility or coverage restriction is imposed on
the tape for this comparison.

Partition the remaining nonconstant words into c sets independent
**within** each set on the current affine space. Use each word's
entire eight-plane packet. For c = 0 set e = 0, use A(h) and pay
no exception. Otherwise singletons always work. For each physical
column j let mⱼ/c be an integer upper bound on the number of words
from any one set in its eight-column tile. For a sharper bound one
can use separate counts for each weight. Here replace all weights
by two and pad each set to its bound with independent grid digits.
All these choices precede the readings. With a uniform balanced
digit U define the reference excess in column j by

    Rⱼ = ceil(c ∑_{i=1}^{mⱼ/c} (2Uᵢ²−43)₊ / 50).

Use independent digits on this reference grid. Let Gⱼ be the
piecewise linear lower convex hull at knots 50r of
floor(−6 log₂ Pr[Rⱼ ≥ r]). Take Gⱼ(0) = 0 for an empty column.
These are nonnegative, increasing convex functions on the needed
intervals. Define S = ∑ⱼ Gⱼ(eⱼ). Then

    E[2^(S/8) | exposure] ≤ ρ³⁸⁴⁰⁰ 4⁵¹² < 2¹⁰²⁵.           (19)

Indeed, e is the average of c vectors, each equal to c times the
excess of one set. Apply convexity of the exponential of the sum
of convex functions **before** taking the conditional expectation.
For each summand the field readings are independent uniform on
their joint projection, so comparison with full grids costs at
most ρ³⁸⁴⁰⁰. Padding and doubling can only increase the test.
On each full grid the different digits of one word are independent
and occur in different columns. The columns therefore factor.
The fourth-root telescope from [tail_score](EntropyScope.lean.in)
bounds each expectation by 4. Average the c bounds. This does not
multiply probabilities across sets, even if two sets are copies.
The inequality is marginal on the omitted projection and never
conditions on the values of the primary independent readings.

Let K₂ = 8(1024 + 169). Thus S ≥ K₂ has probability below
2⁻¹⁶⁸, including after averaging over all exposures. For
i = ceil(eⱼ/50) use b'ⱼ(0) = 0 and b'ⱼ(i) = floor Gⱼ(50(i−1))
for i > 0. Use just 0 ≤ i ≤ ceil(85mⱼ/50). Write

    Fⱼₜ(q) = max_l [Vⱼ(q+l) − u bⱼ(l)],       u = 125000t,

using the original primary score bins b and feasible l from (18).
Before reading e choose the best of any tested t in that formula
and v ≥ 0. Use the deterministic price numerator

    C(h) = min_{t,v} [uK + vK₂
           + ∑ⱼ max_i (Fⱼₜ(ceil(hⱼ/50)+i) − v b'ⱼ(i))].       (20)

Outside the new exception A(H) ≤ C(h). Use monotonicity of F,
subadditivity of rounding up, and the actual i at each maximum.
This holds simultaneously for the rate choices made with the same
score. One may also use v = 0 alone at no exception cost. The
strict remaining sufficient inequality is

    E[1{passing, uncovered} p(C(h)/D)] < B − 2⁻¹⁶⁸.           (21)

The subtraction is from the available budget for this proof step.
The right side of (18) is unchanged. On parts with a fixed upper
profile and unknown coverage, keep the true probability of uncovered
passage or upper-bound its indicator by one. The prior on X₂
must include every earlier exposure, including choices of
unfavorable rank. The estimate does not discharge a field of
Retained.Estimates.

## Exact thresholds for (20)

[residual_price.py](residual_price.py) uses integer polynomial
coefficients for the grid law. For P(X) = ∑_x X^((2x²−43)₊)
and Q = P^n it uses P Q' = n P' Q with Q(0) = P(0)^n.
All divisions are exact. The first four powers are checked by
direct enumeration. Before taking any floor on the convex hull
the slopes are checked with rational arithmetic.

The uniform ceiling on h below is in energy units for **each**
column, assuming the same m in all 64 tiles. The checker records
a specific pair of rates for each entry and verifies both sides
of the cutoff at a distance of 50. No optimality over rates or
partitions is claimed. The cap column uses the previously checked
30100 ceiling with the deterministic 85m charge removed.

| m | Cap only | c = 1 | c = 4 | c = 16 |
|---:|---:|---:|---:|---:|
| 32 | 27350 | 29250 | 29000 | 28300 |
| 64 | 24650 | 28650 | 28300 | 27400 |
| 128 | 19200 | 27400 | 26900 | 25800 |
| 192 | 13750 | 26200 | 25550 | 24000 |
| 256 | 8300 | 24850 | 24050 | 21500 |
| 384 | none | 22100 | 20100 | 15050 |

These checks are sufficient conditions on h, not assumptions on
the actual frequency of a rank or an energy pattern. For example,
with 128 missing nonconstant words per tile in four sets the other
energy may be 26900 in every column before (20) charges anything.
This still leaves profiles of large or uneven energy.

For a small check enumerate 625 two-output affine laws over five
with translation (1,3). Of the linear parts, one has rank zero,
144 rank one and 480 rank two. When both readings move, compare the
test (1+x+y)⁴ to the mean of (1+2x)⁴ and (1+2y)⁴ using field
representatives in [0,4]. This holds on every law. Replacing both
readings by independent uniforms directly underestimates the test
in 48 cases. Fixed readings have to stay in the known profile.

## Why the coverage indicator cannot be discarded on every earlier part

Here the primary profile is **exactly** the k = 0, one-group comparison
above. In particular the clipping rule in (18) still assigns some
energy to a grid even for a fixed image word. Use 224 for the bit
ceiling wherever present. There is a reachable rank-zero observation
through X₂ on which, over the actual fresh L₂ proposal,

    E[1{passing} p(A(H)/D) | observation] > 1/256.              (22)

This is a lower bound on the price **before coverage**. It is neither
an estimate for all designs of A nor an unconditional lower bound
violating (18). Its purpose is to distinguish an earlier-mass problem
from a uniform conditional estimate.

### A rank-zero exposure in the original folds

Use [the fixed tape and point generator](physical.hpp) in
[the replay](residual_tape.cpp) and the decoded masks from
[the checker](residual_tape.py). For 0 ≤ r < 1024 let

    b = 315 r mod 1024,
    s = r for r < 640,    s = 640 + 5(r−640) otherwise.

In native block b put the monomial X in big slot s. This comes
from the one coefficient at 2048(512b + floor(s/5)) + 1 of
value 128^(s mod 5) by [Stock.native](../StockSource.lean).
The b form a permutation. The slots are distinct. At ordinary
query zero the root opening vanishes since the monomial has
offset one in the first group of 32 coefficients. Each root
image is X times its slot in the negacyclic ring, hence reveals
that entire slot. The root response also uses only the one
source in each active slot. The driver combines these disjoint
response blocks before computing the quotient and suffix.

Retain the ordinary sequential observations through X₂, in
particular the unrounded root images. For the given earlier
proposals the first two response ranges are [−2,2] and
[−350,413]. The first 640 big slots are known. They comprise
exactly the 10 · 1024 · 128 scalar entries used in T₂. Thus every
image reading has rank zero on this leaf. All actual image digits
are known even before the fresh L₂ mask. Hold the L₂ endpoint
as well. This leaves the original 30 independent 129-bit proposal
words. The probability of this particular earlier observation
is at most q^(−640·2048) from the root readings alone. We never
charge a fresh allowance to each observation.

### A lower estimate using all the L₂ proposals

Let cⱼ be the fixed opening, bit ceiling and fixed image excess in
column j. Let Rⱼ be the packed energy of its **two low and two
middle response cells**, ignoring both high cells. Extend the low
and middle digits to all integer responses by periodicity, including
on failures. Thus 0 ≤ Rⱼ ≤ 57344, and on passage Hⱼ ≥ cⱼ + Rⱼ.
The checker proves the two numerical conditions

    E Rⱼ ≥ 19040 for every j,   Pr[L₂ fails] < 1/10000.        (23)

The following gives the derivation from the integer checks.
For a fixed rotation z of a response column use frequencies
exp(2πihz/256). At one row and fixed support, averaging the 31
independent signs multiplies the corresponding cosines. The
absolute values for v and −v coincide, including at the negacyclic
wrap. At frequencies h = 1,…,64 set

    m = dist(hv,128ℤ),
    d(v) = floor(65536 m²/(3321+m²))/65536.

The absolute cosine is at most 1−d(v). Indeed
cos θ ≤ exp(−θ²/2) on [0,π/2], by integrating tan θ ≥ θ
and taking the endpoint by continuity. Use π > 3.1415 and
exp(x) ≥ 1+x at θ = πm/128.

The initial colex segment of length 2⁹⁸ decomposes by the largest
chosen taps. The first three cylinders have optional (n,k)
equal to (126,31), (122,30), (121,29). This follows by successively
subtracting binom(n,k) in [unrank](../StockSampler.lean).
Let η be the remaining fraction, less than 1/800. In each
cylinder discard the forced factors in absolute value.
For nonnegative entries the mean product on k distinct sites
is at most the kth power of their mean. This follows by
pairwise averaging, which increases the elementary symmetric
sum at fixed total. At least 121 sites remain and k/n ≥ 29/121.
For any rotation let b be 29/121 times the sum of the smallest
121 values of d in the row. The row characteristic has modulus
at most

    min(1, η + 1/(1+b+b²/2+b³/6)).

This follows from (1−x)^k ≤ exp(−kx). The checker rounds these
bounds and each successive multiplication **up** at scale 2⁴⁰.
For every column, multiplying the 30 bounds gives at most .0052
at h = 1 and 10⁻⁸ at h = 2,…,64. These estimates also apply at
frequencies congruent to ±h modulo 128.

At h = 128 the signs do not help. At least 27 rows in every
column have at least eight odd and eight even entries each.
In any of the first three cylinders fix an optional pair of
opposite parity. Supports selecting exactly one of that pair
cancel in pairs, giving an absolute bound
1−2k(n−k)/(n(n−1)) < .64. Including η, the full frequency costs
at most .65²⁷.

Each digit square has mean 43/2 over a full period and every
normalized Fourier coefficient has modulus at most 43/2 by
the triangle inequality. The low square has nonzero modes
only at multiples of 16. The middle square uses the whole
period. Thus the two expected squares, even at different source
columns, sum to at least

    43 − (43/2) (4 · .0052 + (252+16) · 10⁻⁸ + 2 · .65²⁷).

There are 448 weight units in each pair of like planes.
This proves the first bound in (23) with room to spare, without
independence of the low and middle digits. For the second, the
sum over rows of their 31 largest squares is at most 84126 at
every column. Conditional on the support use cosh x ≤ exp(x²/2)
termwise and the exponential Markov inequality. A violation
requires magnitude at least 1912. The resulting union bound
2¹⁸ exp(−1912²/(2·84126)) < 1/10000 is checked by lower Taylor
sums for the exponential.

### Simultaneous lower bound for all primary rates

For each column choose a nonnegative slope sⱼ. For each t let

    dⱼₜ = min_r (Vⱼ(r)−50sⱼr) + max_l (50sⱼl−u bⱼ(l)).

Use all 0 ≤ r ≤ 1600 + max l. The checker confirms
cⱼ+57344 ≤ 80000. Substituting r = ceil((cⱼ+Rⱼ)/50)+l shows
Fⱼₜ(ceil(Hⱼ/50)) ≥ sⱼ(cⱼ+Rⱼ) + dⱼₜ on passes. After taking
the minimum over **all** rates this gives A(H) ≥ Y, where

    Y = min_t (uK + ∑ⱼ (dⱼₜ+sⱼcⱼ)) + ∑ⱼ sⱼRⱼ.

The common slopes matter. Taking a separate expectation before
the rate minimum would have the wrong direction. The checker
chooses slopes by rounding a difference of F at rate 96 near
the nominal energy cⱼ + 19264. This affects only sharpness.
For the replay, the intercept is −1113204798228 and ∑sⱼ is
85435000. Hence E Y ≥ 513477601772 and Y ≤ U = 3785979841772.

Since U ≥ D, on a pass p(A/D) ≥ (Y−T)/(U−T). The right side
is always at most one. Taking expectations and subtracting the
failure allowance in (23) gives (22). In particular

    1/256 < E[1{passing, uncovered} p(A/D) | observation]
            + Pr[passing, covered | observation].              (24)

The recorded third proposal passes with range [−742,779].
Its A equals 566365259946, above D. Its direct numerator using
actual images and the bit ceilings is 74067819281, below T.
It qualifies for a zero charge if the original coverage test
uses the known image values. The example therefore cannot
justify a lower bound on the uncovered price.

[The Lean check](EntropyScope.lean.in) proves `residual_majorant`
for the deterministic second comparison and
`equation_eighteen_of_residual` for (21) implying the original
strict bill in (18), given the score calibration and comparison.
`tape_coverage` verifies (24) given the numerical mean, upper
bound, comparison on uncovered passes and failure bound. The
stock replay, spectral calculation, affine arguments and integer
table tests are written deductions and numerical checks outside
Lean. Neither (18) nor (21) has been established without hypotheses.

## How much of the joint mask law is needed?

The next test removes the need for a law of all 512 columns at
once. It uses two response columns at a time. It can work with
the original coverage predicate even when some direct certificates
go unrecognized. Those histories still have to be paid for.

### A deterministic implication at any rank

On a part before drawing the L₂ mask, use the full tape or a
refinement sufficient to fix X₂, the opening and the image
energies. They do not depend on the fresh mask, by
[foldParts](../StockFold.lean). Average this refinement with
its true mass. Do not condition on passing. Denote the sum of
the opening energy, actual image energy and bit ceiling by gⱼ.
Let Rⱼ now include **all six** packed response cells in column j
and put rⱼ = ceil(Rⱼ/50). For the direct test use

    Wⱼ(x) = Vⱼ(ceil(gⱼ/50) + x).

On passage the sum of these terms at rⱼ is at least the direct
numerator with bit ceilings. Use the table saturation convention.
If this sum is at most T the history qualifies for
[known-image coverage](shift_budget.md#a-computable-sufficient-test-on-any-earlier-part).
Indeed take w = 1 and use the 64 normalized tile sums as thresholds.
They sum to at most 39/40 and no column saturates.

For each i choose a nonempty set Nᵢ of other columns. Choose an
integer s ≥ 0. Verify for every i and 0 ≤ x ≤ s that

    ∑_{j∉Nᵢ} Wⱼ(x) + ∑_{j∈Nᵢ} Wⱼ(min(x,s−x)) ≤ T.             (25)

If no tested pair exceeds s, choose i attaining the largest rᵢ = x.
Any neighbor proves x ≤ s. Every neighbor has rⱼ ≤ min(x,s−x).
Monotonicity and (25) give the direct certificate. The implication
is entirely deterministic. One may also use a fixed primary rate
with Wⱼ(x) = Fⱼₜ(ceil(cⱼ/50)+x) and limit T−uK when cⱼ bounds the
nonresponse part of H in the k = 0 design. This version directly
forces p(A/D) = 0. It does not need recognition by coverage.

Let p₀ be the exact integrand of (18). Disable all edges on parts
without a certificate and set q₀ = p₀ there. For the direct test
keep q₀ = p₀ also on histories with ∑ Wⱼ(rⱼ) ≤ T that remain
uncovered. Set q₀ = 0 elsewhere. The following is sufficient
for (18) with no change of predicate or exceptional mass.

    E q₀ + ∑_{i,j} P[j∈Nᵢ, rᵢ+rⱼ > s] < B.                     (26)

The sum uses ordered pairs. All its probabilities are under the
original fresh law. The sets and thresholds may depend on the
earlier observation. Pair probabilities on failures may be retained
as upper bounds by extending the response digits. In particular no
pairwise independence is needed. [The Lean proof](EntropyScope.lean.in)
checks the maximum argument in `pair_forced` and the strict transfer
in `equation_eighteen_of_pairs` given the certificates, the implication
from a positive bill beyond q₀ to a missed limit, and (26).

### Calibrating the test

For the rank-zero observation above and a flat Rⱼ = 19000 the
primary A is already 513595750399. The direct W still sums to just
496351821753 at flat Rⱼ = 29150. At 29200 the sum is 500634627177.
These flat vectors serve only to test the inequalities.

[The checker](residual_tape.py) certifies (25) with s = 1167 and
up to eleven omitted columns per row **including i**. At each x
start from all prices at y = min(x,s−x) and add the eleven largest
differences Wⱼ(x)−Wⱼ(y). The maximum is 496533385902. Smaller
x below floor(s/2) are covered by monotonicity. Using twelve
differences raises this upper bound to 510928458215. The allowed
omissions can include all cyclic distances one and two. This
avoids comparing responses derived from the same source position
since the three planes from t land at 3t, 3t+1 and 3t+2 modulo 512.
The masks are still shared. The observed maxima of Rⱼ and its high
part were 22058 and 290 respectively.

A detected pair must have Rᵢ+Rⱼ > 58300 since two ceilings sum
to at most one plus the ceiling of the sum. Here is an exact
comparison of what one and two columns can tell us. On a
**reference grid only**, give each column four independent cells
of uniform digits for its low and middle planes, with the original
packing weights. If all columns copy the same four cells, the
probability of a common energy at least 29350 exceeds 2⁻¹¹²,
already enough to make the W sum reach D with no high digits.
If each tested pair has eight independent such cells, its low
and middle energy exceeds 55996 with probability between 2⁻¹⁶⁶
and 2⁻¹⁶⁵. The latter cutoff allows 2304 more energy for the
two high parts. Both comparisons use integer coefficients of

    (∑_{a=−8}^7 X^(a²))^n (∑_{a=−8}^7 X^(2a²))^(3n)

at n = 128 and 256. The two models have the same individual
column distributions. Neither is asserted to be a stock law.
Marginal comparisons by themselves leave a gap even for (25).

### A smaller sufficient moment on the actual proposals

There is a counting obstruction to transferring the full independent
grid by a uniform density bound. After fixing X₂, the 30 words of
129 bits have at most 2³⁸⁷⁰ outcomes. Eight cells of 128 logical
digits have 2⁴⁰⁹⁶ possible grid points. Even an arbitrary map with
uniform input needs a density factor at least 2²²⁶ on its support.
The same bound holds for the unnormalized passing measure if it
contains even one atom of mass at least 2⁻³⁸⁷⁰. Multiplying the
reference tail above by that factor gives no useful bound.

Here is one way to ask only for an energy comparison. Keep all
four high cells of the pair, of combined energy H*. Partition the
eight other cells into m equal sets, each with the same proportion
of single and double weights. For example take successive groups
of eight logical coordinates in each cell for m = 16. Let Lₖ be
the energy after dropping set k. Write a = (m−1)/m, n = 256a,
λ = 81/80, and define the reference moment and the actual test

    Zₙ = (E λ^(U²))^n (E λ^(2U²))^(3n),
    Yᵢⱼ = (1/m) ∑ₖ λ^(Lₖ + a H*),

where U is one uniform balanced digit. The arithmetic-geometric
mean inequality gives Yᵢⱼ ≥ λ^(a(Rᵢ+Rⱼ)) for every proposal,
regardless of dependencies. There is no union charge over k.
For h in the table below the entries are the integer floors of

    log₂(λ^floor(a(58300−2h)) / Zₙ).

The calculation uses integer powers and shifts. The h values
normalize the test. They impose **no upper bound** on H*.

| Retained low and middle digits | h = 300 | h = 600 | h = 1024 |
|---:|---:|---:|---:|
| 1024 | 190 | 180 | 164 |
| 960 | 178 | 168 | 154 |
| 896 | 167 | 157 | 144 |
| 768 | 143 | 135 | 123 |

For example, use s = 1167 on certified parts and disable edges
on the others. With m = 16 an explicit remaining sufficient
comparison on the **whole prior**, for arbitrary requests, is

    2⁻¹⁸ ∑_{i,j} E[1{j∈Nᵢ} Yᵢⱼ] ≤ 2¹² λ^1125 Z₂₄₀.             (27)

This pays at most 2^(18+12−168) = 2⁻¹³⁸ in (26), since
1125 = 1200a. The strict balance E q₀ < B−2⁻¹³⁸ is still needed.
This example spends no second image exception. If (21) is used
on the remaining parts its exception must still be paid once.

The 960-digit grid has 3840 bits. This removes the numerical
support obstruction above to a projected comparison. It gives
no lower bound on the support under the true law. In particular,
conditioning on all tap positions leaves only 930 sign bits.
Bounding the projected density after that conditioning would
lose at least 2910 bits for a normalized conditional law.
The recommendation is to attack (27) directly on the summed
energies, carrying each mask's single support and its signs
through the two columns, and to keep the original earlier
weights on histories where this is expensive. A proof of the
moment on just one earlier observation cannot pay for the
remainder. Neither (27) nor the balance on q₀ is proved, and
their failure would not refute (18) or completeness.
