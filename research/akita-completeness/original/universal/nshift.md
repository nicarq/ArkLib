# First eighty destinations of the high digit

Under the two alternatives and the weak-lift subprobability law of nfixed.md, use the following improved negative log₂ tail rates. These are for each fixed k with j=(3k+2) mod 512 below 80. Run nedge.py and nshift.py after the nfixed checks. The six columns are in script order, using inclusive k ranges.

    k       16…25    0…15   341…351   170…175 or 352…367   176…191   192…196
     7000    5.51    5.48     6.92           5.94            6.88      6.42
    10000   17.46   17.40    20.95          18.81           20.88     19.95
    12000   27.88   27.80    32.92          29.63           32.83     31.51
    15000   46.79   46.71    53.62          48.07           53.60     51.80
    20000   82.71   82.92    90.47          80.55           90.85     88.51
    33000  161.48  161.48   161.48         161.48          161.48    161.48

The respective counts are 10,16,11,22,16,5. On the maximum of all eighty, summation gives 12.18,22.76,41.60,75.77,155.15 bits at 10000,12000,15000,20000,33000. The near-threshold rates still fall short of 35 at 12000. These are individual prospective bounds. There is no assertion of independence across k or conditional on passing a later test.

## Opening and suffix readings

Use nedge.md. In particular the consistency improvement uses only a clean marginal with the affected low cell omitted, by projecting the true mask average onto the first 98 field entries. Deal with the arbitrary final 30 entries by a deterministic shift. At frequency n the norm of their transformed vector is ≤340, since each group of four logical coordinates has weights with sum of squares seven and at most eight groups are touched. The transformed mean of the first 98 entries has norm ≤53 by orthogonality. Split at t=22000 so the extra log price for this cell at slope 1/c is bounded by grid(22000,53,1)+340²/(c−22000). Add at most 224·3840 for its unknown part in the trace. This needs no independence between the shift and the good positions.

At k=352…367 the additional first-slice upper cell can instead be priced as one ordinary grid with possible final forced zero. Leave this contribution and all F terms until the other bounds uniform in the first 256 setup slots are complete. In particular use the affected-cell Hölder split conditionally on that prefix and the earlier root readings independent of T₀, on the positive comparison. The resulting spectral price integrates each B₁ grid at the original slope 1/c. In the script this is increased to the log price at 1/(c−a) multiplied by (c−a)/c, valid by log convexity. Apply the same Jensen step for the trace, with the corresponding increased moment. The exceptions of nedge.md and these grid extensions fit the slack of nopen.py. Indeed one can allow 256 more field words and the additional TV and rank errors before the factor 1.10. No t=65 or t=109 opening is used as a fresh reading in this proof.

The number of early F cells is at most 17. The remaining new grid count, excluding ordinary low, is at most six, even including the special suffix entry. One may keep 18 in the trace proof of nfixed.md. For k below 26 the fifth fixed opening merges into E as directed in nedge.md. Its partner in the same mask row may still be a random cell, so include 3211264 extra in the trace allowance of the whole rows meeting E. For the norm use the quartet split as before.

## Affected low digits

There is exactly one cell at a source column in [129,141). In case its plane is low, obtain the entire single-cell density with no orientation loss. At fixed earlier prefix on the T₀ grid use the Cauchy replica of rawlinear.md but retain all 44 raw source rows 65…108. The other mask factors, in particular the one with the A₀ dependence, have modulus at most one and disappear before this step. For a nonzero character on the 128 low letters let i of the sixteen eight-site residue vectors be nonzero. After the replica, condition on the two mask tables. The characteristic of the differences has modulus bounded by a product across these i residues, by disjointness of their T₀ words. In each residue divide the frequency vector by its largest common power of two and use the binary convolution on live sites of ../l3/damping.md. Each odd result yields a nonzero low frequency, hence a factor at most .7. With H the number of such results, the residue bound is .7^H.

Conditional on the second support table and using only the first table, the binary image is translated and has each atom ≤2⁻³²³² on 4608 bits. This is the rank 4552 and 44·30 loss of damping.md. Thus for i≥2, E .7^(iH)≤2⁻³²³²(1+.7^i)^4608. For i=1 use the weight ≤600 count plus .7^600. Apply Hölder with exponent i across residues and take the square root for the replica. The script bounds the resulting characteristic times binom(16,i)16^(8i) by 2⁻⁵⁵ for every i. Thus the pointwise relative density costs less than 1+2⁻⁵⁰. This is a marginal result after mask averaging, used only in the affected factor. Its log loss is included in the .004 clean allowance, since this allowance is multiplied by (c−a)/c≥117/340.

The affected middle cell uses the nfixed.md estimate without alteration. If only the high appears at an affected column, there is no affected low or middle cost. The adjustment for the omitted row applies only in this case. Otherwise use the original 30000 squared-error bound. The affected low cell in the consistency case uses the same marginal density after dropping the nedge truncation weight.

## Centering a clean middle group

Retain the upper mask grades of ../terminal/projection.md. For each grade let r be the group size and β its earlier Fourier factor. The grades array gives also the singleton bound u, split point L and eventual subgaussian denominator v. Here u bounds the sum of the singleton derivative contributions through harmonic 14,

    Σ_{a=1,…,14} exp(−.00153 D a²)/(16 sin(πa/256)).

For the relative Fourier coefficient R_a(t) of exp(t d₁) at such a frequency, the geometric sum of the sixteen values gives

    R_a(t) = R'_a(0) 2 tanh(t/2)/(1 ± i cot(πa/16) tanh(t/2)),
    |R'_a(0)| = 1/(32 |sin(πa/256)|).

The sign depends on character convention. At |t|≤L the difference from the linear term has modulus at most 2.7 |R'_a(0)| t², using |s−tanh s|≤|s|³/3. Both constant checks are in nshift.py.

Write U=Σ|tᵢ| on the group and let d be the real vector of singleton derivatives after multiplying by the actual characteristic functions and summing harmonics through 14. Then |dᵢ|≤u. Let H be the ratio of the true positive test moment to its independent uniform moment. When U≤L use log H≤H−1, expand, and retain the linear term. The nonlinear singleton residual is at most 2.7u Σ tᵢ². For support size s≥2 use (βU)^s/s! from projection.md, and keep the original large-frequency residual. For U>L use log H≤βU+exp(−25.8) and |d·t|≤uU. Thus

    log H ≤ d·t + x Σ tᵢ² + exp(−25.8),
    x=max(2.7u+r Σ_{s=2,…,r} β^s L^(s−2)/s!, r(β+u)/L).

Apply Hölder over the 8/r groups. The centered proxy is at most (21.25+2x)8/r, with mean shift d independent of the slopes. This is a proxy with the displayed additive residual in log, which is why the derivatives need not be exact means. The transformed shift norm is at most 114u. By the same orthogonal transform and Gaussian identity the log moment at slope 1/c is bounded, up to that residual, by

    log(c/(c−v)) + (m+114u)²/(c−v),   v≥224(21.25+2x)8/r.

Here m is 57 or 17 as before. Use the smaller of this and the old mid. Across all groups the same .001 total allowance for the residual suffices.

## Assembly

The spectral bounds are in both and prices. The F Jensen estimate stays outside the affected split as described above. Use the trace quantile of nfixed.md and the same failure budget. For E of size r=4 or 5 the Jensen variable in nprice.md is now the energy divided by 224r, the threshold a at knot b is min(1432804r,112·224rb), and the Parseval bound for the weighted frequency sum uses 4·112·224rb/a. All other parts of the endpoint integration of nprice.md are unchanged. In particular all earlier mask exposures used by these inequalities are tests before L2 selection.
