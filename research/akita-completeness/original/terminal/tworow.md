# L4 with two free T₂ rows

This is a conditional estimate on the unchanged honest experiment. It reduces the [four-row](free4.md) projection to **any two complete rows** chosen among rows 7,8,9,10 of X₃. It uses no assumption on the number of distinct T₁ products, the native rank or the query. The comparison, admission condition and earlier moment still have to be paid on the actual law. The original masks, truncation, openings, retries and charges for the first passing nonce are retained.

## Conditions

Use [the same affine comparison](free4.md#conditions-and-conclusion) with two rows. Specifically, on an earlier observation let all T₂ products be recorded except the two sets of 64 products with indices [64r−414,64r−350) for the two chosen r. On the remaining directions these 128 products together must be free, followed by the two B₂,D₂ pairs and the V₂ readings, or use the more general nonnegative comparison of free4.md. The density cost allowed for these grids is η^(300·128+768). The selected rows can be chosen on disjoint earlier events before the comparison. In particular a choice using the observed low Fourier score or a subsequent mask would require a separate argument. There is no surjectivity test on the remaining 172 T₂ products. They may contain zeros and repetitions.

Let A map a mask tuple to the weighted raw response with just the two rows replaced by packed logical means −1/2. Retain all other cells, including the comparison binary cells. Let U be the sum of the ten opening energies outside the two rows at the actual L3 point. Use a prospective L3 tuple c. On the joint event in question require p₃≥1/40 and C₃≤Δ with Δ an upper charge measurable on the exterior, point and c. In particular Δ=0 works when T₃ has full rank. The calculation does not require B₃,D₃ or V₃.

Use any one row of this table. All logarithms are natural. The third column is the internal low-digit tilt u in millionths.

| T in 10⁻⁹ | L | u in 10⁻⁶ | Actual raw tilt t in 10⁻⁹, rounded up |
|---:|---:|---:|---:|
| 86 | 17 | 94 | 85.943 |
| 92 | 23 | 100 | 91.694 |
| 98 | 29 | 106 | 97.493 |
| 102 | 33 | 110 | 101.387 |

On the earlier subprobability, the exterior binary comparison and independent point and c, require

    E 1_D exp(T(‖Ac‖²−958000000) + 1024T (U+Δ−1166000)₊) ≤ exp(L).

D may retain earlier conditions on this measure, the qualifying mask and endpoint tests below, and other conditions on these variables used in the proof. When using the test U+Δ≤1166000 omit the positive part. Any additional exceptional probability must be charged separately. The indicator p₃≥1/40 can depend on the free rows and is used before the grid comparison, without conditioning on passage.

Then the joint probability of reaching X₄ with the indicated conditions and E₄≥25,033,103 is **below exp(−92)**, apart from any earlier comparison errors and exceptions outside D. [tworow.py](tworow.py) verifies all four lines, using [signgrid.py](signgrid.py). This implication, like the L4 admission test of [uniform.md](../uniform/uniform.md), holds for each fixed request on the specified events. It does not show those events have sufficient mass for every request.

## Rounding on a prospective signed pair

Use the notation of [e4.md](e4.md#rounding), including ℓ=r+1/2, J=−∑wzℓ and Vᵢ=E zᵢ² at fixed c. This calculation is on the untilted grid. Retain one copy of passage for the quadratic Taylor bound. In [all4.md](all4.md#low-digits-and-rounding) the degree-two projection is bounded by counting odd sites. For two donors also use the signs and the next bit.

Write the signed support of a row as 31 points S in ℤ/256, placing the positive coefficients at their positions and negative coefficients at positions plus 128. Thus S has no antipodes. For l not divisible by 128 put D(l)=31−|S∩(S+l)|. Each shift cycle contains antipodes. The chosen sites along these cycles form exactly D(l) nonempty runs. The number of signed masks with D(l)=i is at most binom(256,i) binom(30,i−1), by choosing the starts and positive lengths in their sorted order. Exclude any l with D₁(l)+D₂(l)≤11. A union over 254 oriented shifts gives probability below exp(−100) before selection, dividing by 2²⁵⁸. Reflection and a common sign change do not affect the test.

For an output character with physical frequencies h,k on two distinct sites, let g=Cᵀf mod 32 before Pᵀ in each row. The squared norm of the component in product degrees ≤j is bounded by

    z₀^(−j) ∏ [z₀+(1−z₀)|φ((Pᵀg)ᵢ)|²],    z₀=.035,

where φ is the uniform logical digit characteristic and the product runs over all sites and donors. Indeed each centered factor included in the orthogonal expansion gets weight z₀. For j=2 multiply the square root by √3 in units of √(VᵢVₖ), using the fourth moment of a constant plus independent signs. For j=1 multiply by √Vᵢ. The resulting numerical prefactors after normalization are at most 50 and 6. By the finite checks in rounding(), each odd site of g pays .655 and each site equal to 2 modulo four pays .433. The checks cover both singletons and pairs before Pᵀ.

Suppose both h and k are odd and the coordinate difference is l modulo 128. In a donor let n be the number of overlapping support sites, a=31−n, and b the number of overlap sums equal to 2 modulo four. The nonoverlap sites give 2a odd outputs. The other n−b overlaps cancel modulo four. At a fixed relative orientation the latter count is |S∩(S+l′)|, where l′ is one of the two lifts of l. In fact the two input residues modulo four are signs, so cancellation picks one of the two relative signs of the shifted coefficients with the wrap sign included. The same lift applies in both donors, since h,k and the output locations are common. Thus a+b=D(l′). Since .655²≤.433, the degree-two comparison costs ≤50·.433¹². If just one frequency is odd the two rows give 62 odd sites and the price is ≤50·.655⁶².

For even h,k a nonzero even frequency **after** Pᵀ forces a centered factor because its digit characteristic vanishes. In each packing group containing an input of g not divisible by 16 at least one such factor occurs. For minimum valuation e=1,2 with both valuations equal, repeat the overlap argument after dividing by 2ᵉ. The 2a+b sites have valuation e or e+1, giving at least half that many forced factors. Together the two donors give at least six, so the projection vanishes. For unequal valuations the one minimum gives 31 sites per donor, and the same conclusion holds even at e=3. At equal valuation three, 2a sites in each donor force at least a inclusions. Only a=1 in both rows can survive since an odd-size binary support has no nonzero period. For one fixed support at most 31 nonzero lags have overlap 30, by summing all overlaps to get 31·30. Use direct Cauchy on these lags. At h=k=16 use direct Cauchy on every lag. The one-site first moment vanishes at even frequencies, since every donor contributes at least one forced factor, also at 16 by odd support size.

The absolute Fourier masses of ℓ are bounded by 22 on odd frequencies and 37 overall. At valuation three the mass is √2 and at 16 it is 1/2. Conversely the one-site odd bound is 6·.655⁶². Using |z|≤5952 and the lag permutation bound as in all4.md,

    ∑ |E J_column| < 1,
    E J_column² ≤ 900 ∑ wᵢ Vᵢ.

The second inequality uses the coefficient
    2(31/2)² + 224(1/4 + 22²·50·.433¹² + 37²·50·.655⁶²) + 31·4.

## Keeping both rows for the low digits

Use [tilted4.md](tilted4.md#joint-raw-and-low-integral) with a=.9, s=au and p=s(1+1/270)/1024. Bound the suffix by 41664. Apply the adaptive comparison to T₃−C₃, the first-passing density 40, then the stipulated T₂ and binary comparisons. Keep U+Δ outside the conditional two-row integral. In the first Hölder factor jointly price the two opening rows, exp(pW/a) and the low factors at u. The same Gaussian clipping costs 1000/999. The trace contribution of the two rows is G=1024·12152·85/4. Since both are full rows, a uniform operator and trace-square ratio bound D=4·2·31² suffices for every sign configuration.

At the retained Gaussian argument the two-row digits are independent with permissible tilts. Use the protected face of [tilted4.md](tilted4.md), starting at zero, restricting or flipping at a Boolean axis when needed. Both complete rows have the same face. It has 64 or 32 columns. Hold the other columns fixed. Apply Hölder in **only this face**, with exponents 4/3 for its low factors and 4 for the opening exponential. Thus both donor masks can still be used in every column price. The opening factor for two independent rows at 4u is bounded by η²⁵⁶ M(4u)² exp(.10) before its fourth root. This uses the endpoint and lane calculation of tilted4.md, uniform in all other columns. The two-row price is bounded by that calculation since both rows are included in the common lane test and its pair moment ratio is below 9. The endpoint exclusion is ≤2⁻¹⁵⁵ plus 4 binom(9,2)/Q² for two Boolean axes, charged once before the selection factor. Q=(2³²−99)⁴.

For 32 protected columns one may add 32 arbitrary columns to this Hölder split to use exactly 64 low factors. Retaining their additional opening terms as translations in the opening branch leaves its uniform bound unchanged. The rest of the low factors are then priced at u. Apply [signgrid.md](signgrid.md) at u and 4u/3 with x=99, on the **same** signed masks. Their combined log price beyond the grid moments, inside the first Hölder factor, is bounded by

    (7/8) price(step,2,99) + (3/32) price(4 step/3,2,99).

The union of bad masks at the two steps costs at most 2 exp(−99) before the selection factor. Both the mask and point exceptions are costs for bounded events. Extend the Gaussian normalization integral and apply the raw determinant estimate of e4.md. The second Hölder factor uses the rounding inequality above with the pass and Taylor argument of e4.md. The resulting t is given by raw() and satisfies s/1024<t≤T. Hölder from zero bounds the remaining moment by exp(tL/T), since the comparison measure has mass at most one before charging explicit grid densities. The script raises the main estimate to power twenty and uses upper and lower rational exponential series to compare with the residual probability budget.
