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
