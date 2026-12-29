# L3 from a pre-mask shape test with five donors

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use tests 1 and 2 in m5.md, the weak root lift and T₂ projection for groups of 64. Replace test 3 by the following deterministic test at S₂ **before drawing the L2 masks**. Take the matrix G of l3/shape.md for each pair of positions but omit rows 24,…,28 entirely, leaving the other 25 mask blocks. For each pair require tr G≤T, ‖G‖≤L and tr(G²)≤RL for one of these choices. Entries are in millions. The choice can vary with the pair.

    T      L for R=T     L for R=T/4
    40        2.38           2.99
    50        2.14           2.81
    60        1.84           2.63
    70        1.53           2.46
    80        1.25           2.26
    90        1.00           1.95
    100       0.78           1.66

The same joint L3 bound **below 2⁻¹⁴⁰** holds. This does not price the probability of failing a test. The use of the full comparison of complete.md is important, since we keep indicators for arbitrary pairs simultaneously through the donor comparison. Run gram5.py beside m5.py. It also uses terminal/weighted.py for a certified logarithm.

## Conditional prices

Use complete.md in place of the windows in m5.md. Use the protected faces of terminal/early.md with no omission. Use 240c+72d plus the original maximum fee of that proof, i.e. max(0,64(c₂/2−c),16(d₂/2−d)). The eight U₄ prices of row 29 need no deterministic cap since every earlier suffix reading is retained. Give row 29 the same treatment as rows 14 and 15, with weight u/3 each. Thus t=.66, u=.165, w=.175 in m5.md, and the only change to C besides the weights is that the second Row(U₄,·) exponent is 3/u. The proof for the other rows stays unchanged.

At the pre-T₂ stage use variance grades from frequency.md through 10 million, and norm bins with upper endpoints 7000,7500,…,14000 for the maximum in test 3 of m5.md. A grade and a bin determine the tilt and the upper norm used in every price. The last high-plane tail risk is paid once, since each mask tuple and all non-donors, hence the bin, can be fixed before varying the five raw rows. Every bin-mixed kernel bound after donor integration depends on the earlier masked history only through the norm-bin indicator, the grade, and the remaining opening prices. In particular the prices at fixed bin and grade have no L2 mask dependence. Charge overflow directly at the eventual mask step. As in m5.md, drop any projection indicators after their use, and apply the L2 proposal domination before integrating the fresh masks. The matrix conditions use only non-donors. Thus after the five-row integration one can retain them in bounding norm-bin probabilities without conditioning a donor law on its own translations.

For ceiling N and grade i write 2⁻ᵐ⁽ᴺ˒ⁱ⁾ for the main term after charging the remaining opening expectations and taking the downward integer rounding from m5.md. All m are positive. Let pᵢ be the mass of grade i intersected with the overlap event on the actual five fresh masks. The pᵢ are common to all earlier histories. For the first bin the mass contribution is bounded by Σ pᵢ 2⁻ᵐ⁽⁷⁰⁰⁰˒ⁱ⁾, apart from the common densities. Later bins use the following estimate.

## Joint price of a grade and a large translation

At a fixed S₂ non-donor array and one pair write the translation with mean donors as Aξ+Bζ, with ξ the 25 fresh masks and ζ the five fresh masks. Then AAᵀ=G. The mean-donor matrix H=BBᵀ satisfies tr H=125440, ‖H‖≤71680. Indeed the packed constant mean has norm squared 56. Each of 10 mean cells contributes 224·56 to trace. At any odd frequency conjugacy bounds its squared evaluation by 64·56. Use the two-cell spectral bound in l3/shape.md. The following estimate uses its directional proxy V=21/80 for all the independent fresh masks.

Choose k∈{3,4,5,6}. To bound the probability of grade i and norm >n, apply the auxiliary Gaussian identity for the exponent ‖Aξ+Bζ‖²/(2VY). At a fixed Gaussian vector apply Hölder with exponents k/(k−1), k to the indicator and exponential involving ζ only. The resulting moment is at most

    pᵢ^(1−1/k) det(I−(G+kH)/Y)^(−1/2),

for Y>‖G+kH‖. The Gaussian identity follows by integrating the linear exponent with the norm denominator √(VY). Thus no independence of the variance estimate and the norm is assumed. For norm overflow alone take k=1 and suppress the indicator.

Put T'=T+125440k, L'=L+71680k, R'=R+2·125440k. The three corresponding bounds hold for G+kH by tr(GH)≤L tr H and tr(H²)≤71680 tr H. With D=n²/V>T', use the logarithm-series estimate in terminal/weighted.md at L'/Y=(D−T')/(D−T'+R'). The probability is at most pᵢ^(1−1/k) 2⁻ˢ for

    S=(D−T'−R' log(1+(D−T')/R'))/(2L' log 2).

Choose k=4 when n is 7000 or 8000, and k=3 at every other finite lower endpoint. The script checks S≥155−bₖ for **every** allowed triple with this same k, where bₖ is defined below and depends only on N,k. Thus the bound is uniform in all earlier data satisfying the shape condition. This is needed before removing the shape restrictions and using the remaining opening calculations. In the overflow bin S≥155 holds with k=1.

## Arithmetic

For finite bins N>7000 set n=N−500. Let bₖ be a rounded-down exponent with

    (Σ pᵢ 2^(−k m(N,i)/(k−1)))^((k−1)/k) ≤ 2^(−bₖ).

This holds using the convex mask majorant of frequency.md at the powered prices, truncating the exponents downward and working at scale 2⁴⁰⁰. At the right endpoint use the final grade price before raising the secant and extending. No overflow mass needs this majorization since it is charged separately. For the variance overflow use the convex ramp (v−9500000)₊/500000 on v equal to the variance majorant. The same cap comparison as in m5.md gives mass ≤2⁻¹⁵². The script retains only the nondominated pairs of variance and cap, which is sufficient for all these nondecreasing functions.

For a fixed k, summing the displayed grade probabilities times their opening price after applying that price gives at most 18^(1/k)·2⁻¹⁵⁵≤3·2⁻¹⁵⁵ by Hölder over the list of 18 grades. The first bin uses the unpowered bound 2⁻¹⁴⁹. Taking a union over the 512 possible offending pairs suffices for every later bin, including overflow. The earlier and retry terms are those of m5.md with the smaller earlier comparison charge from complete.md.
