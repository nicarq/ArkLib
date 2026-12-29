# Joint mask estimates for five rows

Consider any five fixed independent prospective L2 masks in [StockSampler](../StockSampler.lean), each with 31 signs on the first 2⁹⁸ supports in colex order. At the corresponding five complete X₂ grid rows, take any fixed translations on the other rows, possibly chosen using these masks but independent of the five grids. Use the middle digit, weights and high-plane estimate of [scorewide](scorewide.md). The following prices concern randomness of the masks alone. They have no native matrix, point or query hypothesis. Applying them to X₂ requires the separate grid comparison.

For each row of the table, outside a common overlap exception of mass ≤64·2⁻¹⁵¹ and additional mass ≤4·2⁻ᵇ, the maximum K of summed squared mask evaluations at an odd root, and the mean and variance of a weighted middle side, are bounded as shown. One side is a single 128-word cell. The moments are on the grid conditional on the masks and fixed translations. The bounds hold simultaneously for every choice of translations. Use the full list of 29 thresholds in [maskgrade.py](maskgrade.py). At a first passing L2 nonce multiply mask masses by 1.01. Each b controls its own tail, so the probability in a bin ending at b must use the previous threshold for its upper bound. The cutoff of the common exception is paid once.

| b | K | Mean | Variance |
|---:|---:|---:|---:|
| 3 | 580 | 5,862 | 499,000 |
| 7 | 680 | 5,864 | 539,000 |
| 15 | 860 | 5,869 | 620,000 |
| 30 | 1,160 | 5,878 | 822,000 |
| 50 | 1,530 | 5,889 | 1,244,000 |
| 100 | 2,310 | 5,908 | 3,122,000 |
| 150 | 3,040 | 5,922 | 5,882,000 |

## Integrated square of the autocorrelations

Write Cₐ for negacyclic convolution by mask a. Let Rⱼ denote the sum over masks of the autocorrelation at signed lag j, and Y=Σ_{j=1}^{127} Rⱼ². Thus R₀=155. Let Y° use ordinary cyclic lags on five vectors of 128 independent real standard normal variables. For every positive integer p,

    E Yᵖ ≤ (.082)ᵖ E (Y°)ᵖ.

Expand the signed products, replacing each wrap sign by +1 before bounding terms. An odd exponent at any site contributes zero. At the remaining monomials, [the prefix bound](../l3/shape.md) gives at most .246 per distinct site, including sites in different rows by independence. Compare to a centered Gaussian of variance √.082 per site. Its second moment is larger than .246, its fourth moment equals .246 and subsequent even moments are increasing. All coefficients after removal of wrap signs are nonnegative. The polynomial is homogeneous of degree 4p, giving the displayed factor. This comparison only removes signs in the proof of this particular moment.

For the ordinary cyclic transform use two real modes of weight w=1 and 63 conjugate pairs of weight w=2. On an orthonormal real basis the sums of squares Uᵢ across the five vectors in each mode are independent chi squares of 5wᵢ degrees. The unnormalized squared evaluations sum to (128/wᵢ)Uᵢ per frequency. Put S=Σ Uᵢ and H=Σ (2/wᵢ)Uᵢ². Parseval gives Y°=64H−S². In the checker chi(n,k) is the order-k moment of the chi square of n degrees. grow computes the moments of H by binomial convolution. Since H/S² is a function only of the direction and independent of the squared radius S,

    E [Hʲ S^(2p−2j)] = E Hʲ · chi(640,2p)/chi(640,2j).

Thus events evaluates the required Gaussian moments exactly, including the cancellation of the zero lag. It checks a Markov bound 2⁻ᵇ for Y>f with a choice of p≤84 for each line. This is the first of four costs.

Let W be diagonal with entries one on the two singleton intervals of the packing and two elsewhere, so W is the packing matrix times its transpose. Set C=Σ Cₐ W Cₐᵀ. Its diagonal eᵢ is 310−nᵢ for nᵢ the count of taps on singleton positions at output i. Its off-diagonal entries have magnitudes cᵢⱼ of [frequency](frequency.md). At each of the 128 odd frequencies let Kᵢ be the sum of squared evaluations. In the unitary negacyclic Fourier basis each entry of C is the corresponding entry of transformed W multiplied by an inner product of evaluation vectors. The squared modulus of this inner product is at most KᵢKⱼ≤(Kᵢ²+Kⱼ²)/2. The squared entries of transformed W sum to 13/4 in each row and column since its square has constant diagonal 13/4 in this basis. The mean of eᵢ is 155·7/4. Hence on the indicated event,

    Σ_{i≠j} cᵢⱼ² ≤ (13/4) Σ Kᵢ² − 128 (155·7/4)²
                  ≤ 128 ((13/4) f + 3·155²/16).

Here Σ Kᵢ²=128(Y+155²) by signed Parseval. No cost for the number of lags occurs in this estimate.

## The other three costs

* Use the [radial recurrence](../uniform/uniform.md) to degree 127. Its zero harmonic argument holds through degree 254, strictly below 256. For a fixed odd root this gives the full-support sum of the first 127 moments of its squared evaluation, averaged over signs. Convolve the five independent sums. Extend each nonnegative sum from the prefix to the full shell, retaining denominator 2⁴⁹⁰. The checker chooses a Markov power and includes the 64-fold union over conjugate pairs. This proves the price 2⁻ᵇ for max Kᵢ>K.
* The exceptional price for any nᵢ outside [l,h] is 2⁻ᵇ. Extend the supports in the same way, convolve five counts binom(32,j)binom(96,31−j), and take a union over 64 distinct placements since nᵢ₊₆₄=nᵢ.
* For the bound cᵢⱼ≤u, use the transfer of frequency.md with exponent a/20 on c and zero on the singleton count. Bound its two signs by twice the one-sign estimate and take a union over 128·63 pairs up to reversal. At distance 64 the signed sum is zero. The following extra factor on the support sum is used. After the cosh comparison and before extending to the full shell, each support has positive weight equal to a product of coshes on occupied edges. The ratio for any single exchange is bounded above and below by M and 1/M for M=cosh((a/10) log 2)². A new vertex can add at most two occupied edges, and removing a vertex can only decrease this weight. With n remaining vertices and k sites to place, sum the exchange bound on the bipartite graph joining a support missing the last position to those containing it. The two degrees are k and n−k. Thus the chance of missing that position on the weighted law is at most (n−k)M/(k+(n−k)M), including when previous sites have already been fixed. All supports missing that position come first in the colex list. Recurse on the partial child, using that the prefix mass is increasing in the chance of entering the first child when the conditional bounds on both children are held fixed. That is prefix_mass with M rounded upwards. The weighted prefix restriction saves the fifth power of this factor from the full transfer bound. The final Markov check at u+1 gives 2⁻ᵇ.

## From these four costs to the variance

Use [the individual middle estimate](scorewide.md) and [the covariance calculation](frequency.md), including their frequency, overlap and common high-harmonic checks. Two refinements apply to the middle digit alone.

1. Its centered square has zero amplitude at 128, checked in lag.py. Delete .25 and the terms using one frequency of 128 from the bound in frequency.py. The code retains the separate .001 allowance.
2. For the two true first harmonics each marginal contains only scalar frequencies of magnitude ≤2. For q=eᵢ+eⱼ the product of moduli therefore lies in [G₂^q,G^q] with G₂=.993586, by the two cosine checks. The joint frequencies have magnitude at most four, giving [g^k,G^k] for k=q±2c, as in frequency.md. Their phases after centering agree. Use the larger endpoint difference separately for each sign. The checker subtracts only rounded-down savings.

The resulting estimate is costs(s,c)/D with s=nᵢ+nⱼ. The single-site bounds on the mean and diagonal second moment are convex in nᵢ. Use the chord on [l,h] at 155/4, the exact mean in every residue class modulo four. For displacement 64 use c=0 and maximize over s.

For the remaining ordered pairs and physical energy weights wᵢ, group by w=wᵢwⱼ. The counts for w=1,2,4 are 960,6144,9024. In each group the mean of s is 77.5 since each coordinate of either weight occurs equally often in each role of that weight. For predetermined rational numbers r≥0 common to the groups and d_w per group, bound

    w costs(s,c)/D ≤ x_w + d_w(s−77.5) + r c²

by taking the finite maximum for x_w. Sum using the integrated autocorrelation bound and the exact means of s. This gives the variance estimate after including the diagonal, the distance-64 terms and the common high-frequency error of 500. All rounded coefficient and moment checks are integer or rational. The numerical choices of slopes carry no probabilistic assumption. This proof supplies a distribution for the three scalar bounds in scorewide.md. It does not price the remaining translated norms or a deficient root comparison.

## One additional row on a side

For six fixed masks the second table in [maskgrade.py](maskgrade.py) has the same four costs. For example at b=3 the new bounds are K=660, μ=5558 and V=346000. Take this table separately on rows 23–28 and 24–29 and the five-mask table on their intersection. Outside the common overlap exception for the intersection, the probability of at least one failure at threshold b is at most 12·2⁻ᵇ. This uses no independence between the tables.

Here are the changes in verify(6,six). Put d=186 in place of 155. Adding one row adds at most 31 to either unsigned overlap, so the exponents 21,43 in the high-frequency calculation still hold. The marginal high exponent and alias multiplicity may still use 155 and five. Now eᵢ=2d−nᵢ, q=4d−s, and each ordered group has average s=d/2. The same Gaussian comparison uses degrees 6wᵢ, total 768, and the same coefficient .082. The spectral and position convolutions use six factors with denominator 2⁵⁸⁸. The support-exchange argument takes the sixth power of its prefix bound. All diagonal and covariance calculations after those substitutions are unchanged.
