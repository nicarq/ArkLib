# A joint L3 reduction with the suffix restored

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

**Scope.** In the [original experiment](../Challenge.lean) take an identical nonzero packet with E₀=0 and the parity unit of [repeated.md](repeated.md). Keep the setup shared throughout. Let G be the intersection on reaching L3 of these tests, using [the column notation](../l3/earlier.md).

1. The pre-T₂ image projection for each group of 64 consecutive columns is onto.
2. For every j<240 the opening and high-plane energy satisfies oⱼ+Hⱼ≤5800. For 240≤j<512 the high plane satisfies Hⱼ≤700.

Write p₃ for the actual L3 admission score. Then

    Pr[G and p₃<1/40] + E[1{G and p₃≥1/40}(1−p₃)⁴⁰⁹⁶] < 2⁻¹⁴¹.

In particular, the same price bounds the joint exhaustion on G. The two tests on G are **open** for these requests. No setup failure or upper-plane tail estimate is inferred from their appearance in G. [missing.py](missing.py) checks this numerical reduction. It includes the actual earlier nonce and bit-pool laws where applicable. At L3 itself the implementation uses the unfiltered 129-bit proposals.

## Holding the necessary entries

On the qualifying earlier leaves use the [joint projection](lift.md) for all eleven Y and the boundary product 65. Use [the high-quotient calculation](upper.md) to reach 109 and restore the required part of A₁. Then use [the opening correction](outer.md) to restore the required part of D₁, keeping its complete reduction. All these directions preserve the earlier witness, the low products and the first two formal B₁ slices. Fix the low products before the first two B₁ slices. The B₁ multipliers in those slices are then known. The quotient is affine in the raw T₁ and setup coordinates on this leaf, even before taking digits. The two boundary products can be retained at their actual values while varying Y since the projection is joint.

For the final two B₁ slices use the last part of lift.md. On the good readings, replace the two formal outputs by free field words and drop the corresponding rank indicator. This comparison is made before releasing Y, with its bad mass priced on the earlier Y projection. The original first 32 large setup slots fix all compression products once the reduced B₁ and D₁ are supplied. The consistency term uses only X₁, the point and the selected mask. Thus the other entries in X₂ are retained except for the omitted upper chunks just described. Here a retained value may be random under the outer average. The argument uses the constant size of fibers of the respective affine projections. It does not condition Y on the conclusion of a later rank test.

Select a sufficient omission according to the homogeneous divisors. Denote by a,d in {0,1,2} the numbers of omitted chunks of A₁ and D₁ respectively. The omission sets can be chosen before revealing Y. The D₁ choice uses the larger gcd from the fifteen raw differences, even when the actual correction space is larger. Its test uses no B₀ bits. Conditional on the passing root tuple, t≠0 and the L1 point, the upper price for A₁ is uniform. Hence the joint mass of these choices is at most 2^(−xₐ−y_d) on prospective L1 draws, where

    x=(0,26,57),     y=(0,33,61).

Only the actual chunk positions depend on which endpoint is lost. All estimates below take the maximum over those positions. For a pair with j equal to 224+16k+b, k=0,…,7 and b one of the omitted A₁ chunks 0 or 15, the first response cell may have an unknown translation. The corresponding D₁ indices are 416+2k+b with b=0 or 1. Only the first side is affected, since all these suffix entries occur in row 29 at j+58·512. No omitted coefficient enters the other side of that pair. Even if the omitted quotient depends on all of Y, this loss is local to the stated cells.

## Price for a missing side, usable independently of the input family

Use [the periodic comparison](repeat.md) and its actual [five-mask average](frequency.md). On a missing side replace W by the deterministic upper bound 28672 before averaging Y. The other side uses the original uniform donors. This is a pointwise inequality for each admitted proposal, and the pointwise majorant extends to all prospective masks. This step does not bound H by a fixed input norm. The H and opening contributions were taken from the tests on G on the true history before dropping their indicators. The T₂ comparison is applied first on the actual pre-image leaf. These details avoid any substitution of a new setup in a trial already chosen as the first success.

Let T denote the single-cell dominating law of repeat.md, and T′ an independent copy. For any u modulo 128, let I be the affected roles among j=u+128ℓ and J the others. Write fⱼ for the positive increasing splines there. For I empty use E ∏ⱼ fⱼ(T+T′). Otherwise the upper price at u is

    [E ∏_{j∈J} fⱼ(T+T′)² · E ∏_{j∈I} fⱼ(28672+T)²]^(1/2).

Indeed apply Cauchy–Schwarz between the two families and the product inequality of repeat.md within each. Squaring a spline or translating its argument by a nonnegative constant preserves the required monotonicity of it and its first two derivatives. This needs no independence among roles. In particular two missing chunks can affect two different roles of the same u. After the pointwise replacement the products over u integrate independently on the digit comparison grid, at fixed retained entries and prospective masks. The original joint event can then be bounded by the resulting nonnegative majorant. Discarding a condition on an omitted or resampled value is permitted only after its implications are used.

For each mask variance ceiling take the best checked tilt for the two omission counts, after maximizing over all permitted chunk positions. The splines are rounded up on their original grid. The square root for the product price is rounded up at precision 96 bits. Use [the same convex majorant over mask correlations](frequency.md), on the very same five masks, for each set of counts. Choosing the tilt from their grade and the earlier omission counts is valid at the T₂ comparison. For grade bounds exceeding one use the direct event price one. The following table gives lower bounds on the bits of decay before the selection and density costs or the earlier tests for those counts.

| a \ d | 0 | 1 | 2 |
|---:|---:|---:|---:|
| 0 | 142 | 116 | 94 |
| 1 | 117 | 94 | 77 |
| 2 | 96 | 77 | 61 |

For entries bₐ_d set M=Σₐ,d 2^(−xₐ−y_d−bₐ_d). With R=1.001 and S=1.01 the full cost is bounded by

    R(2⁻¹⁴⁸+512·2⁻¹⁶⁰)+(39/40)⁴⁰⁹⁶
       + S³ [R M + 64·2⁻¹⁵¹ + Σ_{b∈E} 2⁻ᵇ],
    E = {3067,201,6000,163,151,301}.

The six exclusions are the cyclic transform, parity, index 65, high-quotient defect, opening defect and late B₁ comparison. The 109 comparison comes jointly from the high-quotient step, so no separate price for 109 is used. S³ covers the L1 and L2 first-passing multipliers and the eleven-product field-to-digit comparison. The early root parity cost already includes its own selection. The overlap exclusion is paid only once. All other terms come from frequency.md. Their sum is less than 2⁻¹⁴¹. This is a written estimate with exact arithmetic checks, separate from the [Lean budget implication](../StockBudget.lean).
