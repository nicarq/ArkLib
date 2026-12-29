# One-pair translations for the weak root lift

Fix a returned root proposal satisfying suffix.md in the actual Stock.{native,foldParts,next,response} experiment. Average over the earlier ideal setup and points on the unnormalized reached measure of scorewide.md, and over one prospective L2 tuple, before L2 selection. There is no assumption on the first 65 products F or on the ordinary point. Take the two Z₂ responses at k and k+512 for one fixed k<512 with rows 24 through 28 replaced by their packed logical means −1/2. Let N be their joint norm with the sqrt(w) scale of scorewide.md. The conclusion also holds for a second experiment with one additional cell per pair replaced by the same mean, row 29 at k for k<192 or row 23 at k+512 for k≥192. No extra masks or proposals are introduced. Each experiment has the following upper bounds, in negative base-two logs, on the joint mass with N above the indicated threshold.

    threshold     h=0     h=1     h=2
      7000        3.54    2.69    2.06
     10000       13.75   11.45    9.66
     12000       23.12   19.72   17.01
     15000       39.97   35.09   30.95
     20000       70.83   65.14   59.73
     30000      136.02  129.60  123.43
     34000      161.20  156.02  149.70
     35000      161.82  161.21  156.29

Here h is the number of hits in the following list, counting half-open intervals.

* k<64 or 416≤k<448 (opening 64, 65 or 109).
* 192≤k<224, 352≤k<432, 240≤k<256 or 320≤k<328 (one suffix cell).

There are 296,200,16 pairs respectively in the three classes. This is a prospective bound, with earlier comparison costs already included. Summing according to these counts bounds the maximum. For example 35000 gives over 151 bits on the maximum. To use this on a first passing L2 sample include the L2 stopping price separately. A use with additional indicators can drop them by positivity. No independence of these estimates from the opening or image costs of scorewide.md is claimed. Its j indexes the destination of the high digit only, k=171(j−2) mod 512. All 512 choices occur.

Run nopen.py and nfixed.py with ../terminal on PYTHONPATH and assertions enabled. The second table is printed in hundredths of bits. The estimates use the checked inequalities of ../terminal/{projection,raw}.md, ../l3/{shape,damping}.md, and rawlinear.md, suffixcap.md, marginal.md in this folder. Only the single-cell and single-pair bounds are used from earlier work where the inference combining different digits at one column was withdrawn.

## Earlier marginal and layout

Use complete.md including the substituted A₁ quotient and late B₁. Its earlier exceptions are paid separately. The formal substitution can retain all entries up through L1, before the L2 mask. Use suffix.md also for the prefix of 256 setup slots, D₀, and substituted B₀, independent of T₀. Use a prospective L1 mask by the stopped estimate of ../../carry/argument.md (factor below 1.01), with unrestricted integer digits agreeing on passing. A late indicator is never used to give freshness to an earlier price. In particular an indicator on the earlier mask or exposure can be imposed and paid before any exponential moments, then dropped separately where not needed. The underlying probability space for the comparisons can use independent centered 32-bit T₀ words, uniform field entries of the substituted products and the original conditional law of any earlier omitted readings. The latter can be extended arbitrarily off the true T₀ support, respecting the short alphabet.

Separate the four X₂ opening cells in rows 12,13 into E. These are determined by the fixed early X₁ and L1 endpoint. Separate h further cells H₀ as listed above. Treat any binary cells separately. All remaining nonpadding cells form R, which includes the other side of any mixed row. By Stock.foldParts, suffix.md, and layout(k) in nfixed.py these consist of

1. 8 low, 8 middle, 8 high Z₁ cells,
2. at most 18 individual early F cells, each with its own zero or uniform marginal by marginal.md,
3. at most 6 independent digit cells from T₁[65:110], A₁ and O₁ at X₁ rows 66 through 108, on the comparison specified below, and
4. at most 11 means.

The extra possible mean addresses are in [24128,29888), so this simply uses one fewer of the late raw cells. A forced last scalar zero in the A₁ comparison can increase the norm of the transformed mean by at most 1, by the formula of ../terminal/fixed.md. Other component and energy bounds still hold there.

For O₁ use prioropen.md and ../terminal/raw.md with the 43 complete rows and the actual 24 columns C={floor((k+512i)/48):0≤i<24}. The intervals removed around C have radius two so the complete eleven-digit group misses C. Use ordinal <8, 2≤c<254, all sixteen choices of low offset, and the exposure of digits 8,9 as in prioropen.md. This does not preserve any part of A₀ depending on T₀. nopen.py checks the moment recurrence on all offsets, splitting at column bit 6 or bit 5 if 6 was lost. For no Boolean axis the exponent is at least 352 and for one Boolean axis at least 267. Thus the joint omitted mass on this grid for divergence over 1/512 is below 2⁻¹⁹⁶ including double Boolean points. At the surviving exposures the upper density is at most 1024/1023. This comparison can be used keeping each clean Z₁ source and the prefix but is not used with the omitted A₀ entries. Within a joint moment one first integrates the relevant O₁ entries against their independent grids, then drops the exposure indicator. This preserves the original marginal for the clean Z₁ sources. The L1 endpoint is retained throughout the comparison.

The root grid, L1 stopping, opening density and extension of 45 late T₁, the upper A₁ and 43 opening rows cost at most 1.10 together by nopen.py. To see the probability calculation on a common space, use the full earlier grid after extending T₀ and the late T₁ and upper A₁ and dropping prior selection. Keep the good exposure indicator. Expectations involving the independent O₁ comparison cost ≤(1024/1023)η^(43·512) on this space, η=2³²/q. In combining moment bounds by Hölder one can divide the space by this last constant first. Marginal bounds not using O₁ still hold. The individual F extension contributes at most η^2048 in log estimates, included below. The earlier additive exceptions of complete.md, the opening exposure failure, and any final damping failure at grade 180 together fit in 2⁻¹⁶⁸ after densities. Lower damping grades are accounted for inside the quantiles.

## Bounds for R at one odd frequency

Let S(n) be the sum on R of squared unnormalized physical Fourier coefficients at ω=exp(πin/128), n=1,3,…,127. Use the transform of ../terminal/projection.md. Write m=57 at n=1, otherwise m=17. A raw independent cell has upper log moment at slope 1/c equal to grid(c,m,1), using m+1 if one entry could be a forced zero. For the F contribution use Jensen on a list padded to length 18 by zeros. Its log moment is bounded by grid(c,m,18)+.001. This uses uniformity on the unrestricted setup prefix, never after conditioning on F. The E openings are retained only through their fixed endpoint.

Call c=129,…,140 in X₁ affected, with c here referring to the source column. At most one cell of each of the three Z₁ planes has such a source. For the affected high cell first omit the entire contribution of row 109 to the raw response and include it in a rounding-error bound. The other high cells and unaffected middle and low cells can now be integrated on their full T₀ grid. In particular no T₀-dependent root quotient enters. At fixed earlier prefix, root suffix and prospective L1 masks all these Z₁ cells use disjoint T₀ words by the spacing calculation of ../l3/damping.md. Use there the good L1 mask set of grade g. The low cells cost at most 8 independent grids, with log likelihood below .001. The middle cells cost at most 8·mid(c,m,r,β) with r,β from ../terminal/projection.md and residual <.001. The function mid uses the weaker integral upper bound by the interval length. These estimates are uniform in the masks passing that grade.

For the eight high cells use the same Y as in ../terminal/projection.md, raw responses divided by 256, omitting the affected source at row 109. At fixed masks the scalar proxy around the conditional mean is ≤1.55. The squared Frobenius norm for the dependence of the mean on the L1 signs at fixed supports is at most

    31(352·32+8·66·2048)/256² ≤517.

There are 44 T₀ slots per column with mean magnitudes ≤1/2 and 66 other slots of magnitude ≤4, counting eight slices of 128 positions and all 31 shifts. The mask restriction may now be dropped. In transformed real coordinates the proxies are 174 times identity and an additional positive matrix of trace at most 112·517. The squared error of rounding and the omitted row costs at most 114²(7·136²+260²)/256²≤40000 since 31 taps contribute at most 124. Hence the log moment is bounded by top(c) using the Gaussian trace estimate and the split at t in projection.md. This step is uniform in all earlier prefix translations, so one can now use the F bound. Altogether clean in the checker bounds the log moment excluding affected low and middle, with .003 covering the three stated residuals.

For the remaining low and middle cells use the omitted-part argument of rawlinear.md. For a linear test group the 128 sites of each cell into eight orientations, each consisting of 16 consecutive sites starting at a multiple of 16. Apply Hölder over the orientations using exponent 8 inside the linear moment for a single orientation. In each such expectation, expand the positive test on the response residues modulo 256. At the fixed setup take the prospective L1 mask expectation, discard all row characteristic magnitudes except b=66 through 108, apply Cauchy with one replica as in rawlinear.md. There are at most 32 sites so the Hölder exponent 64 there is valid for every Fourier monomial. Their tap positions are distinct by the residue and column indices. The attenuation at nonzero harmonic h in absolute value is bounded by

    .281, .029, .0004, .000005 (the last for all h≥4).

The low digit only uses multiples of 16, so its nonconstant relative sum per site is at most 15·.000005 by positivity. Across 128 sites it costs less than .01 in log. For a middle site at slope t the ratio formula of ../terminal/projection.md gives nonconstant relative sum bounded by 1.51|t|. Indeed the sum of these attenuations divided by 16 sin(πh/256) for h=1,…,128 is below 1.51. Thus the log linear moment retains the grid mean, has centered grid proxy multiplied by 8, and adds 1.51 times the absolute middle slopes. Integrate the resulting bound against the Gaussian as in projection.md, obtaining affected(c,m). Hölder splitting clean and affected yields co(c,r,β,m). The two terms do not assume any mutual independence.

## Energy

Let T=224 times the physical energy of R. At scalar slope s on T/224, energy(s,r,z) is the independent-cell log bound at slope rs with each scalar expectation replaced by 1+(1+z)(E exp(rsw d²)−1), w the logical packing weight and d uniform on −8,…,7. Indeed for a nonconstant harmonic the coefficient is bounded by the zero coefficient of the nonnegative exponential minus one, after removing its constant part. Thus z can be any upper bound on the sum of nonconstant scalar attenuations when they tensorize. For the affected low and middle at slope as use respectively z=.001,.63 and r=8, dividing the sum by 8 by the orientation argument. At fixed masks in grade 180 the ordinary middle cell uses z=.525, r=8, by the singleton form of damping.md with α₁=1.35558, including the residual. The sites in one orientation are independent. Multiplying by the number of cells cancels division by 8. Ordinary low and fresh cells use r=1,z=0, and the F list uses r=18,z=0.

For the high part the physical energy is at most 2(‖Y‖+22)² by the same error estimate before transformation. At any b>1038 with 2bs<1, bound its log moment by

    [log(b/(b−1038))+1023log(b/(b−3.1))]/2 + 2·22²s/(1−2bs).

This uses the covariance trace bound 517 and 3.1+2·517<1038. The 11 means cost 616s. As before use .003 in log for density and residual terms. If z and r are the clean and affected log prices at slopes s and as respectively, Hölder gives the quantile (z+r/a+(1+1/a)p)/s at tail exp(−p). energyT implements this formula.

## Joint quantiles and mask estimate

Put L₀=4·1432804. For each odd n let D(n) be 7/4 times the sum over E of the four squared evaluations at n+64u, u=0,1,2,3. By suffixcap.md, D(n)≤L₀ and the four cells also have energy ≤4·14336. Across the 64 frequencies the sum of the D(n)/L₀ is at most 4·64·14336/818745 by Parseval. D is fixed for every given L1 endpoint and fixed root mask. In particular the moment proof through co above is uniform in that endpoint, with the good exposure indicator retained until its use.

For i=1,…,162 take p=(i+2)log 2. Use grade 180 in the energy calculation, and the first grade at least i+4 in the spectral calculation. quant(i) returns t,l,w with

    T≤t,    max_n 2S(n)≤l,    max_n [2S(n)+D(n)]≤w+L₀

jointly except on mass ≤2⁻ⁱ. The union uses three times exp(−p) and at most two mask exceptions of size ≤2^(−i−4). For l use the sum of one n=1 moment and 63 regular moments. For w, at each tested slope 1/c, each summand for n≠1 receives factor exp((D(n)−L₀)/(2c)). The chord through D=0,L₀ and the preceding sum bound show these factors add to at most 5 even at c=390000. The first receives factor at most one. No opening condition is used through a tilt of F or a change of endpoint law.

At fixed reached X₂ form G=AAᵀ of ../l3/shape.md for this pair, with the stated mean replacements. Let B comprise all mask rows touching E or H₀, and decompose G=G_B+G_rest by whole mask rows. Then at this quantile

    tr G_rest ≤ T'=t+110000,
    tr G_B    ≤ T''=3211264(4+2h),
    ‖G_rest‖ ≤ l'=l+58000,
    ‖G‖      ≤ L=max(l,w+L₀)+1432804h+58000.

Indeed each E row has two E cells, and one H₀ may cost its entire two-cell row for trace. Each cell costs at most 224·14336. Up to two binary cells require at most 2·224² in trace and 2·28672 in squared operator norm. For the norm use the quartet split of suffixcap.md which also handles mixed rows.

For Y>L let f(x)=−log(1−x/Y). The trace of f(G) is at most

    T' f(l')/l' + T'' [f(L)−f(l')]/(L−l').

In fact the two chords bound f eigenvalue by eigenvalue. The sum of the positive parts (λ−l')₊ is at most tr G_B by compressing to the positive spectral subspace and using G_rest≤l'I. Applying the subgaussian determinant comparison of shape.md now gives upper log tail at threshold N of one half this trace bound minus 40N²/(21Y).

No common conditioning on the earlier quantile tests is necessary. For each i the event that no test through i was met has mass ≤2⁻ⁱ. Thus the first successful index is dominated by the integer law of mass 2⁻ⁱ at i=1,…,162 and residual 2⁻¹⁶². Use the running maximum of the preceding probability prices and one on residual. Multiply by 1.10 and add 2⁻¹⁶⁸. nfixed.py uses Decimal with upward rounding, next_plus on correctly rounded transcendentals, and negative numerator for the subtracted threshold charge. The rounded-down bit display subtracts a further hundredth. nopen.py uses rational arithmetic on powers of two. For the maximum over k use the union bound, with no change in the selection experiment.
