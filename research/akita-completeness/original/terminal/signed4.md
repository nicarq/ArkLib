# A signed refinement of the single L4 average

Use tilted4.md with its corrected singleton-only bound for valuation four. This alternative decreases the required tilt T for the earlier expectation. The needed pairs (T·10⁹,L) are any one row below, with the L column at the desired final rate R. As before the joint probability bound is ε+exp(−R). The earlier moment is still a premise. Its event D may retain the additional signed-mask limits defined here. No sign-conditional support probability or restriction in the protocol is imposed.

    u·10⁶   T·10⁹    L at R=94   L at R=92
       96      90         16          18
       98      92         18          20
      100      94         20          22
      103      97         23          25
      106     100         25          27
      110     104         27          29

Run python3 -B spectral4.py in the terminal directory. The changes in the signed branch of tilted4.py are the spectral limits D=11350, Dₜ=7600, their additional discarded mass exp(−97), interpolation of the U Hermite charge from the next whole millionth, and the table. The outer s is always .9u, the U cutoffs are unchanged by rate. All calculations are upper bounds for the original prospective masks before taking a first-passing selection at density 40.

## Prospective mask scores

Use the three T₂ row sets of e4.md. For one of size n and each conjugate pair of odd roots define μ_f as the sum of squared absolute signed mask evaluations there. Sort the 64 values decreasingly. Bounds on partial sums starting at k=1 are as follows. After the listed values use the total 64·31n by real Parseval.

    n=4   2910 5000 5500 6000 6450 6900 7300 7700 7936
    n=5   2910 5150 5750 6300 6800 7300 7800 8250 8700 9150 9600 9920

For the first cap it suffices to check the two sets of five. At a fixed root the full-shell sum of moments of one mask through order 127 is tilted.radial(127)[31], including the binomial count. This is the Newton calculation in ../uniform/uniform.md. It works through total degree 254 for these scalar moments since no nonzero even harmonic below 256 survives. All odd roots give the same calculation. For each larger moment through 179 multiply the preceding upper bound by 961. This covers the prefix sum since we sum nonnegative moments over the larger shell. Divide by 2⁹⁸ per mask as usual. Binomial convolution over the five independent masks bounds the 179th moment of μ_f. Markov at 2910, summed over both sets and all 64 roots, gives maxima() including the factor 40.

For k≥2 choose any k conjugate representatives from the 64 roots, fixing one representative per pair beforehand. Within a row the corresponding 2k real sine and cosine vectors are orthogonal of squared length 64. Use the .2625 proxy of ../l3/shape.md and independent rows. Gaussian linearization gives at t<1/33.6 the bound (1−33.6t)^(−nk) for the exponential average of their summed squares at positive t. Hence for a displayed ceiling a with y=a/33.6>z=nk, the cost for that choice is at most exp(z−y)(y/z)^z. Sum over binom(64,k), over the n−3 sets and multiply by 40. spectral4.py checks that the total additional charge including maxima() is below exp(−97).

## Consequences

In a column let Cᵣ be the negacyclic mask matrix. Since PPᵀ≤2I, the covariance matrix of the raw map is at most 2√w (Σ CᵣCᵣᵀ) √w. The central sum is diagonal in Fourier coordinates with entries μ_f. The weight matrix is 2I−J/4 on quartets as in ../l3/shape.md. No quartet contains both conjugate members, since their odd exponents are incongruent modulo 64. On any quartet let h≥b be the two largest μ values. Dominate the central diagonal by bI+(h−b)eeᵀ for its largest site e. The resulting weighted matrix has norm at most 2(2b+1.75(h−b)), using the single-site diagonal 1.75. Thus D≤3h+.5(h+b)≤11350 by the first two partial sums.

For the squared trace use the lag estimate of e4.md directly on the actual signed autocorrelation sum. Its squared norm equals Σ_f μ_f²/64 by Parseval. Consequently tr((M₀M₀ᵀ)²)/tr(M₀M₀ᵀ) is at most 1664 Σ_f μ_f²/(64·12152n). Consecutive increments of each displayed list from zero are nonincreasing and have the same total as the sorted μ vector. Their partial sums dominate those of μ. Apply summation by parts to the difference of the two square sums, pairing the difference of the sequences with their decreasing sum. The increment square sum therefore bounds Σ μ_f². The checker gives Dₜ≤7600 for both sizes. These uniform estimates apply inside the same integrals as before, with no additional dependence on any T₂ cells.
