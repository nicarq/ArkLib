# Pricing the L4 retry event with the original source

The eight moments in [radial.md](radial.md) may each have **log at most 10.70** if full F₃,B₃,V₃ are available as in [combine.md](combine.md). Include both opening partners D in the B tests. Use either of the Full comparisons there with the opening allowance 705000 or the earlier donor alternative. All their other hypotheses and separate earlier errors remain. This statement concerns each fixed input and query, including arbitrary structured inputs satisfying the comparisons. It does not prove the eight moments or the comparisons. Use [tierprice.py](tierprice.py) for the arithmetic.

The conclusion on this event, apart from the indicated earlier errors, is

    Pr[p₄ < 1/200] < 2⁻¹³⁰,    Pr[1/200 ≤ p₄ < 1/40] < 2⁻¹⁰⁸.

These are **joint** masses with the hypotheses, including p₃≥1/40. The thresholds concern the true one-attempt probability on the original source. No proposal is added, discarded or reweighted by the prover. [TierBudget.lean](../TierBudget.lean) combines these bounds with earlier and later estimates under the original universal quantifier.

## A pointwise test on X₄

Write E for the physical energy of X₄, e=25,033,103, S=776,026,197. For E≤e the [uniform bound](../uniform/uniform.md) gives p₄≥1/40. For E≤28,000,000 the secant of [positive.md](../quadratic/positive.md) gives inner range price below .000265 even at this larger endpoint. In the optional extension of the uniform bound take δ=.19, j=3.9. Then p₄≥1/200 whenever 31E−S≤δ√V_low. In particular, for any 0≤X≤V_low,

    p₄ < 1/200,   E≤28,000,000    implies    E > e + (.19/31)√X.

This implication also holds when V_low vanishes. We keep E>28,000,000 as a separate term at every tilt.

Write Z for the first four rows, the two Z₃ digits, and z for their total squared norm. Discard T₃ energy ≥11,595,063 once, on the actual F₃ paths, at joint cost below 2⁻¹³⁸ by [images.md](../images.md). There is no lost rank correction on F₃. The remaining paths with E≥e have

    z ≥ e − 11,595,063 − 12·224(6·16²+4) − 41664 ≥ 9,250,000.

Here we used the [actual opening and binary maxima](../universal/active.md). This step precedes extending field words to the full grid.

## Choosing X to capture cross terms

Set d=128, p=31/d, a=p·30/127. Let C(u) multiply by u negacyclically over the reals. For each source row i stack its 256 blocks C(uᵢⱼ) to form Lᵢ. Write Hᵢⱼ=LᵢᵀLⱼ off the diagonal and Hᵢᵢ=LᵢᵀLᵢ−EᵢI with Eᵢ the row energy. Write H for the first four by four blocks of this array. By the variance bound,

    V_low = 4p² ∑_{i<j} ‖Hᵢⱼ‖²_F + .628·2a ∑ᵢ ‖Hᵢᵢ‖²_F ≥ .071 ‖H‖²_F.

If the last expression is at least 3,000,000², use X=3,000,000². Otherwise write h=11,270,000, so ‖H‖_F≤h. Put M=[L₀ … L₃]ᵀ, with block column Mⱼ stacking C(Zᵣⱼ)ᵀ over the four rows. We have

    MMᵀ=diag(Eᵣ I)+H,   ‖MMᵀ‖op≤z+h,   tr((MMᵀ)²)≤128 z²+h²,

since all Hᵢᵢ have trace zero. Let u₄,u₅,u₆ be physical rows 4,5,6 of X₄ stacked as vectors. With b=4p²d, use

    X=b ∑_{s=4}^6 ‖M uₛ‖².

A block Hᵣₛ for r<4 and 4≤s≤6 is negacyclic, with first column given by the corresponding component of M uₛ. Its squared Frobenius norm is d times the squared norm of that column. These blocks alone certify X≤V_low. No independence across source rows is being asserted.

## Which integral changes

Apply the pointwise implication before dropping any indicators. For each chosen step j of [radial.py](radial.py) use s=.9j/10⁶. Instead of just exp(s(E−e)), the upper price on the smaller probability event is

    exp(s(E−e)) [exp(−s·.19√X/31)+exp(−s(28,000,000−e))].

The new factor can be averaged at this very tilt. Use the [F₃,B₃,V₃ comparisons](e4.md) in reverse order. The binary suffix in X₄ has 768 field words. Extend them to independent grid words with factor η⁷⁶⁸, η=2³²/(2³²−99). The grid gives 192·128 independent bits. By the bounded-variable exponential bound for each bit, replacing the old price exp(41664s) in [dualcert.py](dualcert.py) costs a multiplicative factor at most

    exp(s(21504−41664)+192·416 s²/8+768·99/(2³²−99)).

There are 192·32 bits of weight one and 192·96 of weight two. This extra density is included only for the new suffix. The earlier binary cells in X₃ retain their old comparison. Freeze the new bits while evaluating the T₃ integral. The comparison applies to nonnegative tests and may discard each successful-rank indicator after using its domination bound. The bits now enter the cross terms as arbitrary translations.

T₃ occupies [1108,1780) in row-major cells, all in rows 4,5,6. The T₃ factor η^(96·128) M(s)^96 already in the price (M here as in e4.md) extends the field grid and normalizes the exponential tilt on those words. Keep Z and the openings fixed. It suffices to bound the expectation of exp(−s·.19√X/31) uniformly on the resulting product of tilted 32-bit words. This replaces only the T₃ integral and the following suffix. Every earlier comparison, including the selected L3 proposal, the opening integration and the version with earlier donor, takes place afterwards. No conditioning on a future test is used.

## A single tilted word

A centered grid word has six low digits D in [−16,15] and a top digit T. Given the low value ℓ=∑Dₖ32ᵏ the top is uniform on −2,…,1 for ℓ≥0 or −1,…,2 for ℓ<0 before tilting. In particular the conditional squared distribution is the same. Under weight exp(x(‖D‖²+T²)), x=s or 2s ≤.000184, the lows stay independent. The density of each low against the uniform law lies between exp(−256x) and exp(256x). Variance as an infimum of mean square displacements then lies between 81 and 90. The mean differs from −.5 by at most .4, using the uniform absolute first moment about −.5. By the fourth moment about that same center and the triangle inequality its centered fourth moment is at most 3·90².

For T the corresponding conditional density ratios are bounded by exp(±4x). Thus Var(T|D)≥1.24 and |E(T|D)|≤.502. For the centered seven-vector Y this gives

    66 ‖u‖² ≤ E[(u,v)·Y]² ≤ 95(‖u‖²+v²),
    E[((u,v)·Y)⁴] ≤ 170²(‖u‖²+v²)².

Here the first expectation denotes the second moment of the scalar projection. For the lower bound apply Cauchy to its mixed term with costs .18 Var(u·D) and v² Var(E(T|D))/.18. The residual v² coefficient is at least 1.24−(1/.18−1).502²≥0. For the upper bound use .03 instead and E T²≤4. Independent centered lows give the projection fourth moment at most 3·90²‖u‖⁴ by expansion. Add the L⁴ norm of the top, at most 2.502|v|, and use √3·90+2.502²<170.

## Variance under the energy tilt

Write X=‖μ+∑ᵢWᵢ‖² for the cross-term choice, with Wᵢ=AᵢYᵢ the independent centered contributions of the T₃ words. The maps Aᵢ are the columns for the seven digits of word i in √b(I₃⊗M) after cell packing. The translation μ is unrestricted. Put Cᵢ=Cov Wᵢ, C=∑ Cᵢ and m=tr C. The [pack map](../StockSource.lean) has PPᵀ diagonal with entries 1,2 summing to 224 in each cell. Hence

    C ≼ 2·95 b(I₃⊗MMᵀ),
    m ≥ m* = b·66·224(2z−28·229376) ≥ 2315000².

Indeed ‖MⱼP‖²_F=224∑ᵣ‖Zᵣⱼ‖² by equal norms of the negacyclic columns. The low cells have multiplicities 1,2,3 on respectively 28,136,92 columns, by enumerating (1108+7i+k) mod 256 for i<96,k<6. A Z column contributes at most 4·224·16²=229376 by the passing range. Counting two copies and subtracting a worst column on each of the 28 deficiencies proves the lower bound.

All seven positions together give ∑ᵢ‖Aᵢ‖²_F≤3b·224z. A packed column uses at most two signed entries, so each ‖Aᵢ‖²_F≤b·4·7·229376 by the triangle inequality. Apply Cauchy to each pair of output coordinates and use the projection fourth moment to get

    R=∑ᵢ E‖Wᵢ‖⁴ ≤ 170² b²·4·7·229376·3·224 z.

We have L=E X=m+‖μ‖². Center X and separate the pair terms 2⟨Wᵢ,Wⱼ⟩ for i<j. They are mutually orthogonal in L² and orthogonal to every one-word term by independence and centering. Their summed variance is at most 2 tr C². For the remaining diagonal and linear sums use the triangle inequality, giving

    Var X ≤ 2 tr C² + (√R + 2√(‖μ‖² ‖C‖op))².

Divide by m². Put t=‖μ‖²/m. Upper bound the right side by A+(√B+√(P t))² using

    A=6(2·95 b)²(128 z²+h²)/(m*)²,   B=170² b²·4·7·229376·3·224 z/(m*)²,
    P=4·2·95 b(z+h)/m*.

Each ratio decreases for z≥9,250,000, since z/m* and 1/m* do. At the left endpoint A+B<.14, P<.28 and BP≤(.14−A−B)(.28−P). This gives Var X≤.14 L² including all translations.

## A scalar upper bound

Let f(x)=exp(−u√x) with u=s·.19/31. Interpolate by the quadratic agreeing at 0 and tangent at L. It dominates f on [0,∞) because its remainder has sign f‴(ξ)x(x−L)²≤0 for x>0. Rolle's theorem here only needs continuity at zero. Taking expectations and using Var X≤.14 L² gives, with y=u√L,

    E f(X) ≤ exp(−y)+.14(1−(1+y/2)exp(−y)).

The same bound holds with y replaced by y₀=u·2315000, since both exp(−y) and .86−.07y decrease and the latter is positive at y₀. It also covers the deterministic choice X=3000000².

Multiply each positive-tilt integral bin in radial.md by the binary factor and this last bound plus the overflow term exp(−s(28,000,000−e)). The two trivial estimates for large radius and many large planes keep their original price 41, sufficient even for the additional density. The common bounded-event exceptions in dualcert.md are paid once at their original prices before this substitution. The checker uses rational upper bounds for all terms. The choice among valid tilts may use floating point.

With the new factors the total coefficient including the two trivial estimates is below exp(−100.87). Thus the rare event costs less than

    exp(10.70−100.87)+exp(−94)+2⁻¹³⁸ < 2⁻¹³⁰.

For the moderate event use the old calculation without any new factors, at exp(10.70−98.44)+exp(−94)<2⁻¹⁰⁸. The checker also verifies an alternative using only the binary comparison at log budget 9.89, without the variance estimate or T₃ discard.

## Later levels

Keep p₃≥1/40 and the stated ranks, and use p₄≥1/200. The upper energy comparison at L5 in [finish4.md](finish4.md) uses no L4 admission bound. In the [L5 range argument](../precursor/joint.md) the L4 first-passing sum enters once, at the prospective L4 proposal. Use 200 instead of 40 at that step. The point, mask and image estimates are unchanged. In [finish5.md](finish5.md) the same change of a single L4 geometric sum in the T₃ comparison multiplies the bound by at most five, still allowing all L5 positions. The joint charges for L5 exhaustion and terminal bad admission respectively are at most

    exp(−96)+5 exp(−94) < 2⁻¹³³,    5 exp(−93) < 5·2⁻¹³⁴.

These statements require the full later hypotheses including F₄ and C₅≤0. There is no new rank conclusion. The common setup exception, all earlier score bounds and coverage of the comparisons still have to be supplied in [TierEstimates](../TierBudget.lean).
