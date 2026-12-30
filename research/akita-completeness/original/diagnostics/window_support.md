# What does the four-window projection actually save?

There are two distinct obstructions to proving [(70)](window_gram.md)
by working separately on each observation through X₂. Both can occur
at zero residual image rank. The first concerns the size of the exact
law. The second concerns slack even with that law in hand. Neither
gives a lower bound on the unrestricted probability of an L3 failure.

## Exact enumeration may still have 2³⁸⁷⁰ outcomes

At fixed X₂ regard the map from the 30 mask polynomials to the
unrounded responses Y as a linear map over
F = ℚ[X]/(X¹²⁸ + 1). This is a field by Eisenstein at two after
translation by one. Write r for its rank, s for the rank after taking
all four-windows W. For every X₂, including the zero array,

    max(0,r−3) ≤ s ≤ r.

Indeed the kernel of the sliding sum on the full codomain is precisely
the three-dimensional space of four-periodic vectors whose first four
entries sum to zero. Intersect with the image of Y. This is a statement
about the ambient linear maps. The mask law is discrete.

Even on that law, the largest atom of W at fixed earlier data before
L₂ passage is at most 2^(−129s). Choose s independent columns and fix the
other masks. Each window value has at most one preimage among the
selected mask tuples. Each decoded mask has probability 2⁻¹²⁹ by the
colex support and sign bits. Average over the other masks. No restriction
on the rank of a setup projection is used. For s = 0 this says only
that an atom has probability at most one.

On the [first rank-zero replay](residual.md#a-rank-zero-exposure-in-the-original-folds)
use just windows beginning at 32k for 0 ≤ k < 30. The entry in row
k, column r is the sum of the four packed polynomials in mask row r
at these positions. The [checker](window_gram.py) obtains determinant
218 after evaluating X at 3 modulo 257. Since 3¹²⁸ = −1 modulo 257,
a zero determinant in F would give zero here as well. The matrix has
integral polynomial entries and reduction by the monic relation
preserves integrality. Thus s = r = 30. All 2³⁸⁷⁰ decoded tuples have
distinct W values before passage. The linear representation alone
saves no outcomes on this observation.

### What can be compressed numerically?

For (69) retain just the upper limits on max Hⱼ, max Cⱼ and G at K = 32.
As a check use 1500, 22000 and 5000000000 respectively. For 1000 A ≤ 17590,
u = 21·10⁹ and v = 30 those limits suffice at every rank whenever all gⱼ
are at most 533. At constant offset 533 the rounded bound is 497518740781.
At 534 it is 499627915437 for these choices. The [integer test](window_gram.py)
also verifies the three limits at the first replay. Keeping its actual
offsets gives 475744838367. This is a sufficient joint test. No lower
bound on its prior mass follows. A proof using uniform thresholds would
need to charge the remainder with its actual multiplicities.

## When every window incurs an artificial price miss

Use the [other rank-zero observation](joint_gate.md#integrating-the-images)
with fixed images of 4817 per cell, lifted from the dense fixture.
For this observation, **every** fresh L₂ proposal satisfies

    P(W) ≥ 779326492255 > T

for every bin partition and all nonnegative rates in (69), even
using a zero low allowance. This assertion concerns the test with
unconstrained shifts. The true direct sum U can be below T.

For 601 positions the only nonzero input cell is row 25 with all
letters −8. Consequently their output at a given coordinate i is
one common value yᵢ, whatever the masks. For each class a choose
the artificial shift Yₐᵢ−yᵢ−128 modulo 256. This is a legal choice
in the maximization of the Gram bound, simultaneously for all 601
positions. On each of them dₜᵢ plus the shift has middle square 64.
Every other contribution is nonnegative. Thus the following vector
p is at most the individual caps and satisfies the joint constraint
∑ⱼ (pⱼ−9632)₊² ≤ G by the very same Gram proof.

    pⱼ = 14336 times the number of these positions with 3t+1 = j mod 512.

The multiplicities of 0, 14336 and 28672 are 151, 121 and 240.
Substitute m = pⱼ, l = 9856 in the defining maximum. The low
penalty vanishes and vG pays for every middle penalty. Drop H and
the opening and bit offsets by monotonicity. The integer lower bound is

    ∑ⱼ Vⱼ(ceil(4817 nⱼ / 50) + ceil(pⱼ / 50) + ceil(9856 / 50))
      = 779326492255,

where nⱼ is four for 80 ≤ j < 240 and five elsewhere. This proof
makes no claim that the artificial shifts sum correctly, meet the
mask identities, or produce an actual passing array. It proves that
a uniform conditional estimate on the bare event P(W) > T cannot
work. The earlier probability of this observation is not estimated
here. In particular it cannot be charged with conditional mass one
on the unrestricted prior.

## Enforcing known zero positions

For arbitrary X₂, whenever xᵣₜ vanishes for every r, Yₜ is zero at
every mask. In class a this forces the entire missing offset Yₐ
to be −dₜ. Fix that offset instead of taking a maximum over all
shifts. If three classes have such positions, the fourth offset is
W₀ minus the sum of the known three. In that case all Y, their
digits and U are determined by W without the Gram relaxation.
This removes the artificial payment on the determined histories
where U ≤ T at **zero cost**, independently of rank. In general
one may intersect the remaining shift choices with the equations
forced by identical input columns. A rowwise feasible set containing
the true shifts suffices for the Gram proof.

The [second checker](window_support.py) regenerates the dense
observation and its fixed rank-zero lift via joint_gate. It finds
18, 28, 4 and 4 zero positions in the four classes. Draw 30 words
with Random(69), replacing word 25 by the support 0 through 30 with
negative signs on the odd sites. This specifies one allowed proposal.
Every choice of three classes recovers the original integer response.
The true U is 200914404863 and the largest response energy is 28914.
Even twice that value is below 58302. Thus the ordered count here is
zero, regardless of coverage. This calculation does not estimate the
probability of other proposals.

Run both `python3 -B diagnostics/window_gram.py` and
`python3 -B diagnostics/window_support.py` from original. In
[Lean](WindowScope.lean.in), `window_anchors` assumes the difference
identities, the known total and one zero in each of three classes.
It proves the reconstruction formula. `window_flat` checks the
artificial middle square. The determinant, stock layout, existence
of these observations and the numerical lower bound are external
checks.

## Decision for the remaining estimate

Use (69) with the exact zero constraints and retain the prior weight
of each earlier observation. Avoid enumerating complete W values or
requiring a uniform conditional price tail. The first replay rules
out guaranteed compression by enumerating W. The second rules out
the uniform price claim even with arbitrary rate optimization for the
unconstrained test. Improving the middle bound alone leaves earlier
offsets, coverage and the joint distribution of the count unresolved.
For (70) the useful next target is a bound under the prior on the
weighted contributions of large G **together with** expensive earlier
offsets after enforcing the input equalities. The smaller three-number
test gives a reproducible benchmark for the necessary numerical scale.
The residual threshold, (33), first passing policy and downstream
accounting are unchanged.
