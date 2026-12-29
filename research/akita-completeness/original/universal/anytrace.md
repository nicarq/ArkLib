# The earlier energy prior at arbitrary native rank

Use the actual earlier mask and setup law of original/Challenge.lean, StockSource.lean and StockFold.lean. No lift, rank or independence test on any native product is required. Fix any input and returned root proposal. Let C consist of physical X₂ rows 0 through 15, D of the remaining 14 rows, with energies E_C and E_D. For each c<256, count the raw slots 256b+c in [16768,28032) whose corresponding native row is nonzero. Any even lower bound m on all 256 counts can be used. In particular **m=0 always applies**. Taking m=44 works whenever all native blocks are active, even if the native image has dimension one over the big ring. Merely having a nonzero block makes its individual product uniform, by original/universal/marginal.md.

Outside total additional probability <2⁻¹³⁹,

    E_D ≤ 80,300,000,     ‖A_D‖² ≤ 1,324,000,000,
    P(reach and E_C > bins(m)[k−1] and good) ≤ 2 exp(−k),  1≤k<100,
    E_C ≤ 230,080,000.

The D bound and the raw contribution of C are the unconditional parts of original/universal/generaltrace.md, using highraw and suffixcap. The rest of C is new. In particular this deletes the local native-slot independence hypotheses of the earlier energy estimate there. It retains no arbitrary posterior weighting of the varied native setup. One may also use the m=0 bounds with further setup weights before averaging fresh L1 signs and point, after imposing the anyhigh tests. At m=0 the only T₀-dependent auxiliary exclusions in this energy proof are those in anyhigh and the older raw-product exclusions. The low and middle estimate then holds even at fixed setup. All costs are on the same original reached submeasure, not necessarily conditional on reaching a level.

## An entire raw packet in one characteristic moment

Use the 32768 groups of sixteen sites from earlytrace.md. Fix c and one group. Give its sites arbitrary integer frequencies modulo 256. Expose the setup, then average the **fresh** masks. Each contributing row gives a real characteristic by sign symmetry. Drop every factor but the m chosen raw ones, bounding their absolute product over setup by Hölder with m equal exponents. For m positive the mth power of each factor is nonnegative. Thus in each separate expectation use just its own one-packet marginal, extending to the full centered binary grid at density η²⁰⁴⁸. The product of the m densities to their respective powers is η²⁰⁴⁸, including when all packets coincide.

In this positive mth power take m independent copies of the selected row mask. At any fixed sum B of the copies the sixteen output sites read disjoint sets of grid words by the stride. Write χₕ(B) for one site's grid characteristic at h. The modulus of the integrated result is at most the product of the sixteen individual bounds

    (E_B |χₕ(B)|¹⁶)^(1/16)

by Hölder. Crucially **each** of these moments may use any even number j≤m of masks in place of m. Indeed realize the modulus power as the characteristic of eight independent grid copies minus eight others, integrate over B, and get the mth power of a real single-mask characteristic. Decreasing m to j increases this power pointwise. This argument precedes the replacement of |χ| by an upper bound, for which monotonicity would need a new proof.

## Pricing the tap averages

Use genc.verify and the scalar digit calculation of generaltrace. In every one of the eleven alignments, at least 80 tap positions are in one of the eight lowest planes. Keep just 80 of them. Thus the sixteenth power of the site's characteristic modulus is at most the product over the kept positions of

    exp(−16·.00149 min(120,dist(h Bᵢ,256ℤ)²)).

This uses the coupled top digit calculation in earlytrace, not an independent eleven-plane extension. Write f(n) for the mean of one such term on a sum of n independent signs, and j for the chosen number of masks. At fixed supports the 80 sign sums are independent. Two alternatives upper bound the expectation.

* Put v≥max f(n)^(1/n) on 1≤n≤j. If v≤1 use the inclusion bound .246 from shape.md on the 48 unkept positions to get [v³¹(1+.246(1/v−1))⁴⁸]ʲ. If v exceeds one use the trivial one instead.
* The support restricted to any given 80 positions has pointwise density below 2.473 relative to 80 independent Bernoulli trials of probability p=.245. Indeed at a specified subset of size i the count is at most binom(48,31−i) out of 2⁹⁸. For all j masks together the expectation is therefore bounded by

      2.473ʲ (Σ_{n=0}^j binom(j,n) pⁿ(1−p)^(j−n) f(n))⁸⁰.

The script uses the first alternative on small frequencies only and takes sixteenth roots. After Hölder all m single-mask bounds have the same upper envelope, independently of packet alignment. Multiply each absolute Fourier coefficient in genc.coeff by the corresponding envelope. Summing over frequencies gives the one-site factor in low(i,m). Counting the self-conjugate frequency twice is harmless. Multiply four factors at 32768s and twelve at twice this value for s=i·10⁻⁸. The .001 log allowance includes density and the L1 first-pass comparison. Anywalk supplies a second bound for the sixteen-site average by Jensen at total weight 917504s. For m=0 take only this latter bound. Hölder across the 32768 equal blocks uses these same costs. The argument also permits using different m per c and averaging their log bounds.

## Application

Use the unchanged unconditional opening estimate of earlytrace. This is uniform in X₁ and uses the fresh L1 opening point before any conditioning on that opening. Add the opening and lower log prices, apply Chernoff as in earlytrace, and separately use anyhigh with an extra .001 for L1 stopping. The price of both energy tails is then at most 2 exp(−k). The initial hard ceilings, raw products and charge are as in generaltrace, taking the worst eight partial marginals. The additional anyhigh exclusion below 2⁻¹⁸⁰ fits that same allowance.

As a consequence the log price of the L4 exterior trace of generaltrace, at N=7 and six products in the two-list test of that note, is bounded as follows. This application still requires those T₁ list comparisons for W and the indicated T₂ image comparison, separately with their exclusions. It **does not** need the old δ≤42 test. It also works with smaller lists arranged as in the first three lines there, subject to the corresponding comparisons. Run anyhigh.py, anywalk.py with the path to original, and anytrace.py using the PYTHONPATH of generaltrace and its prerequisites. The anycost.log entries give upper hundredths at N=7,16,23, with M=6 for six in every part, M=0 and 1 for the first and third schedules of generaltrace. The rest of that proof applies verbatim.

    m               44      24       8       4       2       0
    N=7, M=6      11.71   11.87   12.45   13.98   16.83   22.48
    N=7, M=1      13.17   13.33   13.91   15.44   18.29   23.94

This prior has no intrinsic dependence on a T₁ or T₂ comparison and can be applied separately at L3. It does not by itself remove the maximum-radius condition in pairbound, yield eleven independent donors, or bound an L3 admission probability. In a use without the two-list and image tests take only the C and D conclusions above.

To reproduce with these four notes in original/universal, first check the unrestricted C and D contributions of generaltrace.md (in particular genc.verify, the scalar and opening estimates of earlytrace, highraw and suffixcap) and the prerequisites of anyhigh and anywalk. For the optional exterior prices also check the Schur moment proof of generaltrace. Run `PYTHONPATH=../l3 python3 -B anytrace.py`. Its lines starting with E give the first six upper thresholds. Its price lines are m, M, N and hundredths rounded upward. The code imports generaltrace, earlytrace and genc from this directory and their numerical prerequisites. It uses neither anyproj nor the angular conclusion there. The formulas and rational tests are written arguments. No Lean proof of these new estimates is asserted.
