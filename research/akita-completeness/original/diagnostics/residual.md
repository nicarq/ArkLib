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
