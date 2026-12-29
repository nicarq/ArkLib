# A lower price for the off-diagonal covariance trace

Keep the assumptions and actual averaged off-diagonal covariance trace B of bprice.md and jointquad.md. At v=.0058 this improves the trace factor to

    .022 log E 1_good exp(vB/.022) ≤ 92v.

Hence the two weights in the last section of jointquad.md can be .248 and .022. At t=v/.248 the cost is at most .248 log(1.01²)+v(146+92−192) with v(J−J_ZZ+D₀+2t(A+F)) retained in the other .730 weight. A bound of 125 on this retained statistic would give total log price <1. This note does not show the statistic test or the additional mask premises. Run python3 -B neartrace.py with the jointquad.md and bprice.md checks.

## Two cross terms

Use the logical L,U of jointquad.md. Then ‖Cov(L,U)‖≤.32. On a common site use the bound O(11) of that note since EL=0. On two distinct sites a frequency of L other than 128 pays the unmatched factor G^(54·70), for an error at most 15·28 times this. At frequency 128 the amplitude is 1/2. A U frequency of residue magnitude at least two costs G^(4·464), since the other term vanishes modulo 128 and the full packing cost remains. At actual ±1 each donor gives at least one odd packed tap for the L site, so use 15⁻¹¹ at frequencies within two of 128 as in martcov.md. At ±127 the same argument applies to the parity sum of the two sites when their difference is not a multiple of 32, by the parity observation in jointquad.md. In the three remaining cases use G^464 and amplitude at most .032 for each of these two frequencies. Summing both absolute rows and columns gives the stated bound.

Let X be the centered raw donor response divided by 256, without packing. Write K for the maximum over odd roots of the sum of squared evaluations of the eleven donor masks, as in high4.md. Then

    Cov(L,X)=0,     ‖Cov(U,X)‖ ≤ (.30 K + 1.4√(2K))/256.

For the first claim, fix one raw logical input digit. A different whole donor supplies a uniform low marginal at each output, independently of the fixed digit. For the second let A be the matrix of the concatenated raw donor maps and D the vector of independent centered input digits, so X=AD/256. The entries b of A are 0,±1,±2. We bound E[UDᵀ]. At frequency ±1 of U at site i, inserting one input digit into the characteristic function multiplies the original product by a purely imaginary number with modulus |b| t_{|b|} and sign proportional to b when b≠0. Here

    tⱼ=(cot(πj/256)/2−8 cot(16πj/256))/j,   .522<tⱼ<.528,   j=1,2.

This follows by logarithmic differentiation of the centered digit sine quotient. The phases and original product do not depend on which input letter is inserted. Replacing both tⱼ by .525 the matrix for these two frequencies is a diagonal row multiplier times A, with multiplier norm at most 5.224 G^464·.528<.15. The error per entry is at most |b|·5.224 G^464·.006.

At ±127 the omitted letter leaves at least ten rows with an odd tap, giving a bound 15⁻¹⁰. At every other nonzero frequency in U the undeleted letters pay at least 4(nᵢ−4)≥1840. Indeed an individual raw input coefficient of magnitude one or two gives a frequency of residue magnitude at least two or four respectively, since the nonzero multiples of 16 are absent and the residue magnitude is taken modulo 128. Use the letter bounds through 18 of jointquad.md or the larger-residue cost 216. The error for a nonzero b is therefore at most 4(.064·15⁻¹⁰+28 G^1840), using E|Dⱼ|=4. A zero b contributes nothing by independence. Since ‖A‖_F=√(128·596.75)<277, the combined error has Frobenius norm below 1.4. Use ‖A‖≤√(2K) and multiply by Aᵀ/256 to finish.

## Trace and original-law average

At each step of martcov.md the trace bounds for the three maps applied to L,U,X are 22 b_d, 25.81 b_d and κ b_d respectively, with κ=42.5 K/65536. The U bound uses 5779.6/224<25.81 in each packed evaluation direction, so it applies to every one of these maps in trace. Write the centered high fluctuation as X minus the centered (L+16U)/256. It costs at most (√κ+.34)² b_d. After division by the geometric mean of the relevant b_d, the absolute low-middle, low-high and middle-high trace cross terms, before doubling, are at most

    .32,    .112,    g(K)=1.62+(.30K+1.4√(2K))/256,

respectively. In the last one use Cauchy for the two maps applied to the same U, using 25.81 for each. These are bounds for the trace only.

Using twice the geometric mean at most the sum, valid linear trace coefficients in the two orders of bprice.md are

    22.5,    26.13+g(K),    (√κ+.34)²+.112+g(K).

Use their values at 750 below that point, and their tangent lines above it by concavity. With the role-specific energy notation of bprice.md the checker obtains

    B ≤ 10⁻⁶(8.20 E_Z+1.74 E₂+9.94 M)+.0107(K−750)₊.

The four factors of that note at weights .0068, .00145, .00825 and .0055 suffice. Use the same low-mean allowance, energy and high moment bounds and the prospective mask price with q=.0107 v/.0055. This proves the claimed improvement with all the same earlier removals.
