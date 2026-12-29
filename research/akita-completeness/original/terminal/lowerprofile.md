# Pricing the lower-order mask statistics

Use relax.md with all its earlier tests and exclusions. Additionally discard an event of selected mass below 2.02 exp(−100) before exponential amplification. Use another .04 Hölder weight on the actual mask premium, for a total weight .39. The resulting total log cost is below .311, with

    v(J−J_ZZ+2t(A+F)) + R(r)

retained alongside the remaining radial.md terms at weight .61. Here v=.0058, t=v/.248 and r is the cycle or matching minimum of relax.md. R(r) is already in log units. No further multiplier v applies to it. In particular this step covers p,q,z of relax.md by distributional estimates independent of the input. It does not yet price r or the other earlier conditions. Run python3 -B lowerprofile.py after the prior checks. The function R is nondecreasing, with example upper endpoints

| r at most | R at most |
|---:|---:|
| 400 | .573 |
| 5000 | .645 |
| 20000 | .878 |
| 50000 | 1.341 |
| 100000 | 2.110 |
| 250000 | 4.425 |
| 500000 | 8.339 |
| 1000000 | 16.368 |

## Directional bounds sufficient in relax.md

For h=1,2 use Cʰ of jointquad.md. The estimates there and in relax.md only need that for any allowable evaluation directions u,v in logical coordinates,

    ∑ᵢⱼ |uᵢ vⱼ| C¹ᵢⱼ ≤ p,      ∑ᵢⱼ |uᵢ vⱼ| C²ᵢⱼ ≤ q.

Indeed after replacing the signed gap and private-tap conditions, p enters only in the two-site sums and q only on the edges of the triangle. Thus we can take any upper bounds on these directional quantities, at least 12 and 15 respectively. This can be smaller than the maxima over w used there. Compute z separately as ∑ δᵢδⱼ(C¹ᵢⱼ)². Do not use the optional bound on z from p and q of that note with these replacements. The statistic r is unchanged.

## Lag energies and individual rows

For the eleven donor masks let C be the 128 by 1408 matrix of negacyclic multiplications concatenated across the masks. Put A=CCᵀ. Its entries are the signed autocorrelations of ../l3/earlier.md up to whole signs. For 64 representative odd roots let K_f be the sum of squared unnormalized mask evaluations. These are the eigenvalues of A together with their conjugate copies. Thus the common squared length of each row of A excluding the diagonal is

    V=∑_f K_f²/64−341².

Let D be diagonal in the physical input positions of C, repeating on each mask the physical weights from thirdmask.md minus 1.75, i.e. −.75 on the 32 singleton positions and .25 elsewhere. Put S=CDCᵀ, so the diagonal nᵢ and off-diagonal gᵢⱼ of jointquad.md are the entries of 1.75 A+S. Two facts will control S.

First, for any nonnegative weights w_i of period four,

    ∑_{i≠j} wᵢ Aᵢⱼ Sᵢⱼ = 0.

For a fixed lag j−i with the wrap corrected, Aᵢⱼ is constant and Sᵢⱼ is the sum of signed products of mask entries weighted by the centered physical weights. Translating i through its 128 values moves those weights cyclically on each fixed pair of taps. Every translate of D has zero weighted sum against the period-four w, since its two singleton intervals each have length 16. This proves the assertion lag by lag.

Second, with N=CᵀC we have

    ‖S‖²_F=tr(NDND) ≤ tr(N²D²) = .1875·128(V+341²).

The inequality follows by 2DᵢᵢDⱼⱼ≤Dᵢᵢ²+Dⱼⱼ² in the sum weighted by Nᵢⱼ². Each diagonal block of N² is a negacyclic matrix, thus has constant diagonal. The mean of D² on that block is .1875. Finally tr N²=tr A².

## A weighted pair estimate

Retain the edge comparison |gᵢⱼ|≤β min(nᵢ,nⱼ), β=.42, of relax.md. Take h=1,2 with w a projection pattern of jointquad.md, or h=0 with w=δ. Write j=1 in the first two cases and j=2 in the last case. The pair matrix under consideration is Cʰ for h>0 and the entrywise square of C¹ for h=0. For n in [682−m,682] define

    a(n)=G^(jn),
    b(n)=a(n)² [cosh(2 log(G) β n max(1,h))^j−1]/(βn)².

For every off-diagonal pair its matrix entry is at most

    a(nᵢ) a(nⱼ) + √(b(nᵢ)b(nⱼ)) gᵢⱼ².

To see this, expand cosh or cosh² in powers of g, separate the constant, and use |g|²≤β²nᵢ nⱼ on all powers beyond the second. Cauchy on the resulting positive series proves the bound. Both functions a,b are decreasing convex. For b use cosh² x−1=(cosh(2x)−1)/2 and the integral remainder (cosh x−1)/x²=∫₀¹(1−t) cosh(tx)dt. In each case the positive mixture after multiplication by a(n)² consists of decreasing exponentials since β=.42.

Suppose the largest singleton count sᵢ=682−nᵢ is at most m. Under either uniform weights or the probabilities wᵢ/224, the mean of sᵢ is 341/4 by the period-four property. Set α=341/(4m). Use the chord bounds

    a*= (1−α)a(682)+αa(682−m),     b*= (1−α)b(682)+αb(682−m),
    b₊=b(682−m),    σ=[b₊−b(682)]/2.

Thus σ bounds the standard deviation of b(nᵢ) by its range. The checker rounds powers for upper bounds by lowering the exponent to the next integer and using power(), and for lower bounds by raising the exponent and using the exact power. It expands the hyperbolic cosine into powers before rounding.

For h>0 use Cauchy on ∑ |uᵢ|a(nᵢ), giving square at most 112·128(a*)² since ∑ uᵢ² a(nᵢ)=∑ wᵢ a(nᵢ)/2 by 64-periodicity. The same holds for the second direction. On the remaining term use 2|uᵢ vⱼ|√(bᵢbⱼ)≤uᵢ²bᵢ+vⱼ²bⱼ. The row sums of squared g also have period 64. Thus it remains to control

    ∑_i (wᵢ/224) bᵢ ∑_{k≠i} gᵢₖ².

Put U=1.75² V and H=.1875(V+341²) max(w)/1.75. The last sum is at most

    b* U + 2σ √(UH) + b₊ H.

Indeed expand g=1.75 A+S. The first term uses the common off-diagonal squared norm of A. In the cross term subtract the weighted mean of bᵢ by the lag identity, then apply Cauchy with the same common norm for A and the weighted sum bound H on S. The last term uses b₊. Consequently a bound for either direction pair is

    112 [128(a*)² + b* U + 2σ √(UH) + b₊ H].

For z use the same calculation at h=0 with w=δ. The constant term is now (224 a*)² and the remaining term uses 2δᵢδⱼ√(bᵢbⱼ)≤δᵢ²bᵢ+δⱼ²bⱼ and δᵢ²≤2δᵢ. Thus replacing the leading 112 by 448 suffices for both terms.

## Upper probabilities and integration

Use the grades x=3,7,14,24,36,50,64,76,86,94,100. At each one use the prospective mask law. The checker chooses m so the singleton test of high4.md fails with probability below exp(−x), using 64 possible rotations by periodicity. To bound V, use the partial-sum argument of signed4.md on eleven masks. For any k selected frequencies, at a threshold y·33.6 with y>11k the upper tail is at most

    exp(11k−y) (y/(11k))^(11k).

The routine caps() finds integer thresholds and checks them by rational upper logarithms after multiplying by 64 binom(64,k). Each meets the rate x. Use the total 21824 when reached, by Parseval. The successive differences of the thresholds are checked to be nonincreasing, so the sum of their squares bounds the sum of squared K_f by majorization. Hence at grade x the two required bounds on V and m together fail with probability at most 2 exp(−x).

Take the first grade satisfied, discarding paths satisfying none at the stated additional cost, using 1.01 for first selection. No nesting assumption is required. Let p_x,q_x,z_x be the rational upper bounds from price() at that grade. Let l_x=max(0,x_prev−.7), with x_prev=0 for the first grade. Its selected mass is at most 1.01 exp(−l_x) since the preceding grade must have failed and exp(.7)>2. Define

    R(r)=max_x [v W(p_x,q_x,r,z_x)−.04 l_x].

Then vW≤R(r)+.04 l_x on the actual grade, with W computed using the sufficient directional estimates. The exponential average of l_x is at most 11·1.01 on the retained selected law. Hölder therefore pays at most .04 log(11·1.01) in addition to .214 and leaves R(r) in the shared exponent. This argument bounds the actual selected expectation. It does not assert conditional independence from r or any other history.
