# L3 from simultaneous exceedances on at most four columns

For every fixed request and ordinary query, keep the [fresh experiment](outputlaw.md) and the same physical addresses as [joint40](joint40.md). Here is a different sufficient hypothesis for the third field of [Stock.Challenge](../Challenge.lean). It eliminates the need to control a signed high moment of the output, a separate pre-mask tail, or any joint distribution across all 512 columns. It requires an estimate of **positive joint tails on one through four actual physical columns at a time**. The [single-column lower bound](singlefloor.md) disproves the required estimate for all eleven settings. No shared randomness is removed.

Let Vⱼ be the sum of all actual packed response, image and opening energies in column j on L2 passage plus 224 for 80≤j<272. Columns 0…79 are type n=10 and the remaining 432 are type n=9. The [unconditional table](../l3/review.md) gives the pointwise implication

    p₃ < 1/40   ⇒   Σⱼ U(Vⱼ)/512 > .975.

Here U uses the next multiple of 50 and saturates at 512. Take the first line below for the four-column version. The other lines are separate alternatives. Each uses m columns of one type in each group, grouped by column modulo d, and tests subsets of up to s columns from that group. In the comparison distribution only, let Wₙ be the energy of n independent packed radix-16 planes plus a constant h. This is a numerical scale. No cap h on the high planes plus binary contribution is assumed.

| d | s | h | c | maximum comparison factor 2^(c−136) used here |
|---:|---:|---:|---:|---:|
|1|4|1024|140|16|
|1|5|1024|172|2³⁶|
|1|6|1024|204|2⁶⁸|
|2|4|1024|136|1|
|2|5|1024|166|2³⁰|
|4|5|1024|154|2¹⁸|
|8|5|1024|137|2|
|8|6|1024|151|2¹⁵|
|1|4|448|158|2²²|
|4|4|448|146|2¹⁰|
|8|5|448|154|2¹⁸|

## Test

Let S denote the three fresh successes. At each positive jump ΔU at t=50i−49, let N count columns of the group with Vⱼ≥t. At this threshold use either the deterministic bound N≤m, or one line with 1≤k≤s and k−1≤r<m,

    N ≤ (k−1)(r+1)/k + binom(N,k)/binom(r,k−1).

Indeed consecutive differences of binom(N,k) are binom(N,k−1) and nondecreasing. Take the supporting line through r and r+1. Its inverse intercept is r−binom(r,k)/binom(r,k−1). [OrderLaw.lean](../OrderLaw.lean) proves this inequality and the expansion of binom(N,k) as a sum of indicators on k-subsets.

Multiply each chosen bound by ΔU/512 and sum over all thresholds and groups. Write b for the resulting fixed price and H for the sum of terms involving binom(N,k). Then b+H bounds the table average on every actual history. For the chosen line of the table above [orderprice.py](orderprice.py) fixes the choices and computes x, an upper bound for 2^c E_ref H using independent Wₙ. A sufficient remaining estimate is

    E_fresh[1_S H] ≤ 2⁻¹³⁶ x.


A stronger sufficient test at each selected threshold is that the average over k distinct columns of the group of Pr_fresh[S and all k exceed or equal t] be at most 2^(c−136) Pr[Wₙ≥t]^k. Only the weighted sum is needed. No comparisons after conditioning on individual prefixes are required. Using the same residue modulo four or eight keeps the three low, middle and high source pairs for different columns disjoint. Modulo eight also separates their eight-plane image and opening tiles. The masks and setup values can still create dependencies.

For the first line b<.966550 and x<.007681. Every line satisfies b+x/.992<.975, so the estimate implies the L3 bound by [Counts.third_of_counts](../OrderLaw.lean). For the deterministic choice use index and prior m in the Lean layer, giving zero variable cost and allowance m. For the other choices use index r, prior k−1. The hypotheses are pointwise coverage, a fixed fee below .975 and the indicated bound on the joint price. The table, layout and numeric bounds are written arguments with arithmetic checks.

## Reference and checks

Put A(z)=Σ_{i=−8}^7 z^(i²). One reference packed plane has 32 letters of weight one and 96 of weight two. Thus the counts are the coefficients of P=A(z)^(32n) A(z²)^(96n). For D=A(z)A(z²), differentiate and multiply by D to get

    z D P′ = P · 32n Σ_{i,j=−8}^7 (i²+6j²) z^(i²+2j²).

The constant coefficient of D is one. This determines subsequent coefficients of P by integer division. The checker uses the complement of the computed prefix to bound the entire tail beyond 81,000 and rounds each upper probability q up to a multiple of 2⁻²⁵⁶.


For each k choose the largest r with binom(r,k)≤2^c binom(m,k) q^k. Omit a candidate with r=m. Round both terms of the line up separately to multiples of 2⁻⁷² after substituting the right hand side for binom(N,k). Minimize their sum together with the deterministic choice and break ties as in choice(). These upward roundings only affect the selection and the upper certificates. For a given observed vector the variable charge still uses the exact binomial coefficients.

Run the checker after checking the L3 Fourier table. An optional v1 [setscharge](setscharge.md) data file verifies the deterministic price against the actual column scores. All 142 saved records had zero H on all eleven lines. This diagnostic does not reach the tails needed to estimate the expectation. The reference model omits all dependencies and does not constitute a comparison for the true law.
