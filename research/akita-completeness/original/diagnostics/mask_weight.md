# Separating the low score with the actual masks

This removes a mixed moment from [(32)](mask_blocks.md#what-remains-after-paying-for-the-low-digits)
on parts with a **joint** source comparison. It requires more
information about the earlier law than the two marginal bounds in
(31). It keeps all the dependencies among the middle and high
cells, including the use of every selected mask.

Fix i,j,k as in (32). For any proposal write

    X = β^Lₖ / Z₃₀⁴,     U = β^(Mₖ + (15/16)H* − 1125) / Z₃₀⁴,
    W = (U−512)₊.

Use the integer response digits also off passage, as in (27).
The upper source consists of the input positions giving Mₖ and
H*. By [decompose](../StockSource.lean) and [foldParts](../StockFold.lean),
for column i they have indices 171(i−1) and 171(i−2) modulo 512
and the two corresponding indices 512 higher. The other column
uses j in place of i. Avoiding distances one and two suffices for
disjointness from the low positions. All cells still use the
same mask in each row.

## The source hypothesis

Before reading the fresh masks choose b distinct rows and an
observation fixing the upper source. This may be a partition,
with its actual prior probabilities. Within the observation let
G be an earlier event and g its conditional probability. Require
on the 4b selected logical low cells the pointwise subprobability
bound

    Pr[G, selected tuple = z | observation] ≤ Δ · 16^(−512b),
    Δ = ρ^(512b) 16^d,     ρ = 2³²/q.

Use the [basis argument](mask_blocks.md#two-marginal-comparisons-give-one-joint-bound)
on the remaining affine space when applicable. Count omitted
digits with multiplicity. A conditioning that includes nonlinear
readings needs its own proof. Equivalently it suffices to have
the inequality on each cell of a finer partition with the same
bounds. The other low cells can be **arbitrary functions** of the
earlier data. This allows all deficiencies, including d = 512b.
The estimate then need not be useful. Restrict tested edges to
G, or account separately for their contribution off G.

For any nonnegative W depending on the observation and all fresh
masks, write E for the conditional expectation in this observation.
Then

    E[1_G X W] ≤ 4g E W + 4^d δ_b √(g E W²),                   (36)

with δ₁₀ < 2⁻⁷², δ₁₂ < 2⁻⁸⁸ and δ₁₄ < 2⁻¹⁰³.
One may also fix the other masks and retain only their aggregate
response offsets on the upper positions in the observation, if
the stated density comparison is proved after doing so. The
selected masks must remain fresh. An observed rank of T₂ after
revealing all earlier images does not establish this hypothesis.

## Weighted character bound

Use [the translated transform and valuation](mask_moment.md#frequency-bounds-from-the-actual-packing-map).
At a frequency tuple h let v be the minimum of the four valuations.
First hold the other masks fixed. Write m for the b selected masks,
z for the selected logical inputs and

    key(m) = (Pᵀ Mᵣᵀ hₗ)_{r,l},
    F(z) = E_m W(m) χ_{key(m)}(z).

The contribution from the other low rows is a phase of modulus
one, possibly correlated with z. Remove it by absolute value.
Cauchy on the earlier event bounds the resulting expectation by
√(g Δ E_grid |F|²). Orthogonality gives

    E_grid |F|² = E_{m,m'} W(m)W(m') 1{key(m)=key(m')}
                 ≤ max_m Pr_{m'}[key(m')=key(m)] · E_m W².

Use twice the product bounded by the sum of squares and symmetry,
as in [weighted_fibers](EntropyScope.lean.in) divided by the
square of the mask count. The two copies occur only inside this
norm. Average the other masks with Cauchy. If the maximum
one-row fiber fraction is p, the full fraction is at most p^b.
The resulting nontrivial bound for this frequency is
√(g Δ E W²) p^(b/2). The trivial one is g E W.

For clarity define C(s) as in (30) for n = 30. For j dividing 128
and divisible by four, put

    a_w = m(w,2s)/m(w,s) − 1,
    e_w = ((1+a_w)^(128/j) + (1−a_w)^(128/j))/2,
    D(s,j) = (e₁ e₂³)^j.

For entries multiples of 8/s with their quotients modulo two
having even parity in each class modulo j, the four-cell mass is
at most C(s)⁴ D(s,j). Indeed frequencies divisible by 16/s
give the even mass. The extra multiples of 8/s give a fraction
a_w of this mass at a retained coordinate. At a deleted
coordinate that fraction is zero. Enlarging the parity sum by
restoring the omitted fractions increases it. Exactly j/4 classes
per cell have single weight. The extra parity condition follows
when the valuation after removing the scalar factor 8/s is at
least j, by reduction modulo two and X^j+1.

Let P_j denote the maximum fraction of 31-subsets with prescribed
parities modulo j, using **all subsets in the numerator** and the
actual colex denominator 2⁹⁸. Compute it by maximizing the degree
31 coefficient of E^(j−t) O^t over odd t ≤ min(j,31), where E,O
are the even and odd parts of (1+x)^(128/j). The following
bounds use the single component of minimum valuation for p.

| v | Four-cell mass bound | p or trivial comparison |
|---|---:|---:|
| 400 to 512 | D(1,16) | trivial |
| 392 to 399 | D(1,8) | P₁₆/2 |
| 384 to 391 | C(2)⁴ | 128 P₃₂ |
| 320 to 383 | C(2)⁴ D(2,64) | P₃₂ |
| 256 to 319 | C(4)⁴ | P₆₄ |
| 128 to 255 | C(8)⁴ | 2⁻⁹⁸ |
| 0 to 127 | C(16)⁴ | 2⁻¹²⁹ |

Indeed (30) forces the difference of masks to have valuation at
least 416−v. At valuation 17 the first 16 parity bits are fixed
and one additional bit is fixed. Swapping the two halves of
one odd residue class modulo 16 by toggling bit 4 of the site
index preserves the first 16 bits and flips the next. Over
𝔽₂ this follows from X¹⁶+1 = (X+1)¹⁶. Such a class exists since
31 is odd. This halves the enlarged count before truncation.
At valuation 25 there are at most 2^(32−25) possible syndromes
modulo X³²+1. Valuations at least 128 and 256 fix the support and
the whole signed word respectively. These arguments hold for
each prescribed key, without averaging the key uniformly.

The top mass is below four. Sum the other six mass bounds times
p^(b/2) and multiply by ρ^(256b) to obtain δ_b. This proves (36).
[The exact checker](mask_weight.py) uses rational arithmetic.
It also enumerates 16320 weighted examples with three signs and
a scalar reading modulo four. Substitution of the squared mean
for the second moment fails by up to a factor of two on that set.

## Quantitative test and remaining bills

On a reference grid of independent middle digits and fixed H* =
1200 the root mean square of U is between 2⁷⁶ and 2⁷⁷, from the
product of the second moments of the 480 retained factors. Using
the coarser mass C(2)⁴ and the earlier generating-function bound
p₁₆ for the whole interval [384,400) at b = 10 gives an error
term above 2³⁵ even there. With the table above, δ₁₀ times this
root mean square is between 12 and 13. At b = 9 the last term
alone would still exceed 2⁶³ after multiplication by that norm.
These are comparisons of estimates on a reference distribution.

For a sufficient application let A average over the 512² pairs,
16 deletions and actual observations. Assign zero to unused
comparisons. Each active pair uses a single applicable comparison
per observation, with 2d ≤ 0,16,31 for b = 10,12,14 respectively.
For (32) it now suffices on these comparisons that

    A[g E W] ≤ 128,              A[E W²] ≤ 2¹⁶⁰.                (37)

Indeed 4^d δ_b ≤ 2⁻⁷². The positive part of the mean of X(U−512)
is bounded by the mean of XW. Drop any further edge restrictions
only in this nonnegative bound. By (36) and Cauchy, the average
cost is at most 4·128 + 2^(80−72) = 768, below 1024. This uses
at most three quarters of (32). For X alone take W = 1 in (36)
to obtain the required bound of six. No clipping is applied to
an individual deletion in the original test.

This eliminates the low factor from the remaining mixed estimate
where the source hypothesis holds. It does **not** prove (37)
on the original law. In particular, one cannot use just (31)
or condition on all of X₂ to obtain (36) with small d. If every
selected digit is already fixed and g = 1 the density ratio is
16^(512b). Nonqualifying edges still need a separate bound in
(32) and the low sum, or disable the comparison and include
its actual cost in [(33)](mask_blocks.md#what-remains-after-paying-for-the-low-digits).
A reduced graph still needs (25). The missing estimates concern
the original prior, including shared tape, rank exceptions,
unrecognized coverage and all pass flags. The downstream first
passing law and budgets are unchanged. Only the finite fiber
inequality and the earlier conditional transfers have Lean proofs
here. The Fourier and numerical applications are outside Lean.

## A single capped upper mean suffices

The second moment in (37) can be removed entirely. Use the same
source hypothesis with the following maximum missing digit counts.

| b | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|
| d | 0 | 7 | 11 | 16 | 20 |

First improve (36). Merge v ≥ 396 into the trivial class.
For each component h = 8a, this requires a modulo two to be
divisible by (X+1)¹². Modulo X¹⁶+1 this says the parity pattern
consists of four copies of the same four bits, because
(X+1)¹² = 1+X⁴+X⁸+X¹². In each group of four equal bits sum the
products for all even or all odd. In the notation of D(1,16),
write o_w for the odd version of e_w obtained by subtracting
instead of adding. The four-cell mass is bounded by

    ((e₁⁴+o₁⁴)(e₂⁴+o₂⁴)³)⁴ < 4.

For v in [392,396) use D(1,8) and 2¹¹ P₃₂ since 416−395 = 21.
Keep the other five nontrivial terms. Call the resulting error
coefficient including 4^d in (36) ε. In every column of the table

    ε ≤ ε₀ = (5/8) 2⁻⁷⁶.                                       (38)

[The checker](mask_weight.py) encloses the square root of each
squared term between consecutive multiples of 2⁻¹⁸⁰ using integer
square roots. One more missing digit fails this ceiling for
each b. The v ≥ 400 cut at b = 10 costs more than the entire
allowance in the argument below. Moving all the way to v ≥ 392
would raise the leading mass above four.

Take K = 2¹⁷². With A and U as above, on the original probability
space a sufficient upper estimate on these comparisons is just

    A[g E min(K,U)] ≤ 256.                                      (39)

This uses U itself, including **all** the high energy. Neither
the low estimate in (31) nor either part of (37) is separately
required in this argument.

To see why, discard g = 0 terms. For the full fresh mask m let
v(m) = E[X | observation, G, m] and D(m) = (v(m)−4)₊. Put W = D
in the refined (36). Since (v−4)D = D², this gives

    g E D² ≤ ε².

If the second moment vanishes the conclusion is immediate.
Otherwise square and cancel the positive g E D². For u ≥ 0,

    min(K,vu) ≤ 12 min(K,u) + K D²/432.                        (40)

For u ≤ K remove the first 4u. The remainder t is at most K and
at most Du. For D ≤ 8 take t ≤ 8u. Otherwise
D(t−8u) ≤ (D−8)t ≤ (D−8)K ≤ D³ K/432 by
(D−12)²(D+24) ≥ 0. For larger u the cap suffices. Conditional
expectation of min(K,XU) on G with m fixed is bounded by
min(K,vU) because both K and vU bound that expectation.
Consequently

    E[1_G min(K,XU)] ≤ 12g E min(K,U) + K ε²/432.               (41)

There is no union assumption about the deletions. Detection at
s = 1167 forces the sum over k of XU to be at least 16 · 2¹⁶⁸.
Since the terms are nonnegative, the sum after capping each at
**16** · 2¹⁶⁸ is still at least that large. Hence 2¹⁶⁸ times
the sum of the detected pair probabilities is bounded by the
sum of the corresponding mean capped scores. Further edge,
pass and coverage restrictions can be dropped on the upper
side inside G. Counting all 512² pairs, (39) and (41) give

    2¹⁸ (12 · 256 + K ε₀²/432) < 2³⁰.

This pays at most 2⁻¹³⁸ in (26). The error per pair is at most
25600/27 < 1024. It is essential to retain the factor 5/8 in
(38) at these constants. With coefficient one the calculation
exceeds 4096 per pair. This proves a sufficient replacement for
(27), without an uncapped joint moment.

For general deficiencies one can keep (41) with the actual ε,
or take gK when cheaper. Use the true integrated error budget
2²⁸, including costs of any other pair comparisons. If a whole
comparison is disabled, pay the residual in q₀. Condition (25)
on the enabled graphs and (33) remain necessary for this route.
No claim of (39) for arbitrary histories, or of enough qualifying
sources, has been made.

[The private Lean scope](EntropyScope.lean.in) checks (40) in
`capped_product` and `upper_envelope`, the use of the squared
weighted hypothesis in `upper_only`, and the implication to (18)
from the total comparison, its two budgets, certificates and
remainder in `equation_eighteen_of_upper`. The applications to
the actual keys, conditional expectations and stock observation
partition above are mathematical arguments outside Lean.
