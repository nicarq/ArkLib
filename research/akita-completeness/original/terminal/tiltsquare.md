# One estimate for the response square and arbitrary local weights

Use the independent position comparison in [spreadH.md](spreadH.md). This result retains **arbitrary dependence within each three-digit position**. It also retains the correlation with a tilt depending on all three digits together. The comparison, mask estimates and other hypotheses must hold where they are used. No passing condition is imposed on the comparison grid.

Fix the retained cells and prospective masks. Write Pₖ for the reference law at each of the 1024 positions, and use exactly the three centered projections and Δⱼ in spreadH.md. Their centers are computed under Pₖ throughout. For any real function Tₖ of that position define

    Zₖ=E exp(Tₖ),    Dₖ=exp(Tₖ)/Zₖ,    δₖ²=E(Dₖ−1)²,    q=3λ,   0<q≤6.

Then for H₀=∑ |Δⱼ|² the following bound holds on the product of the Pₖ,

    (1/λ) log E exp(λH₀+∑ Tₖ) ≤ (1/λ)∑ log Zₖ + (1/1024)∑ₖ ∑_{h=0}^6 aₕ δₖʰ.

[tiltsquare.py](tiltsquare.py) computes a=price(K,v,f,q), where K bounds the maximum sum of squared donor mask evaluations as in spreadH.md. The numbers v,f bound the **centered** second and fourth moments of the middle projection in every direction. The original sufficient tests give v=2890 and f=57750000. Alternatively use relaxed(p,q′,r) on the mask statistics of [relax.md](relax.md), with q′ its second statistic. Importantly, a bound on a frequency average of fourth moments alone does not give the directional f here.

For example at q=5 and the original v,f, upper polynomial coefficients are

| K | a₀ | a₁ | a₂ | a₃ | a₄ | a₅ | a₆ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1000 | 3.128 | 12.319 | 20.314 | 4.335 | 1.053 | .102 | .005 |
| 10571 | 3.631 | 14.424 | 27.614 | 7.437 | 2.609 | .463 | .040 |

The upper row needs its own K estimate. The lower row allows every K for eleven weight-31 masks. For δₖ≤.06 the corresponding costs after ∑ log Zₖ/λ are ≤3.942 and ≤4.598 using the unrounded coefficients. These are illustrative conditional inequalities, with no assertion that the actual local weights give such small δₖ. One may instead keep the whole distribution of δₖ.

## Using the inequality

For a complex vector u fixed on the comparison and xⱼ=uⱼ+Δⱼ, a natural choice is

    Tₖ=λ(2√C ∑_{d=0}² Re(conj(u_{j(k,d)}) Yₖd) + s Wₖ),

where Yₖd is the centered complex evaluation in role d, C=tβ² as in spreadH.py, j(k,d)=(3k+d) mod 512 and Wₖ can be the actual energy of the two lower digits. Then add ∑|uⱼ|² to price ∑|xⱼ|²+s∑Wₖ. Neither the linear projection nor the two lower digits require a new independent copy. When the opening depends on the same digits it must first be integrated or treated separately, for instance by [adaptpoint.md](adaptpoint.md) where applicable. An arbitrary realized opening cannot be held fixed in this application.

## Projected power bounds

For each centered role we use upper bounds mᵢ on the absolute values of its **signed** moments in any real unit projection. Write L,M,H for low, middle, high. Put m₀=1 and m₁=0. For each role under density Dₖ the new bound for i>0 is

    mᵢ + δₖ √m₂ᵢ.

This follows from Cauchy on Dₖ−1. We keep m₀ unchanged. No absolute first moment is paid on the original centered distribution.

* L has zero odd moments and m₂ᵢ=(2i−1)!!·2464ⁱ. In the [parity decomposition](column4.md) the subgroup of attainable parities contains the all-ones vector. Before the odd mask multiplication the paired entries can all be made one by choosing one bit of each pair, as can the singletons. Odd multiplication fixes the constant parity vector. Complementing all parities thus preserves their joint law, and reflection around −1/2 preserves the centered low law. Within each of four blocks the parity contribution is a real sign sum. Its 2i norm is at most ((2i−1)!!)^(1/(2i)) times its standard deviation, by coefficientwise comparison of each cosh with the Gaussian exponential. Adding the four norms by the triangle inequality and using Cauchy gives proxy 112. The independent symmetric within-parity contribution has proxy 21·112 with the same Gaussian even moments as upper bounds. Expanding the even power of the sum proves the claim.
* M uses v, √(vf), f for powers two through four and subsequent ratio 886. The centered bound f uses the factor 11/5 of spreadH.md on the uncentered directional fourth moment. For the relaxed estimate use the real projection fourth bound before multiplying by 8/3 in relax.md, also capped by 855⁴.
* H is X+E as in spreadH.md. The raw X is a sum of independent signs after expanding the independent balanced grid digits into bits. Take σ²=42.5·112 K/65536 as its variance proxy, again with Gaussian even moments. The centered rounding term E has magnitude at most 60 and second moment at most e=(√v/16+√2464/256)². Use (√σ²+√e)² at order two. At order 2i≥4 use the smaller of

      2^(2i−1) ((2i−1)!! σ^(2i) + e·60^(2i−2)),     (√((2i−1)σ²)+60)^(2i).

  The first is convexity and the second is the triangle inequality. Use the geometric mean of the neighboring even bounds for odd powers above one. No independence of X and E is assumed.

The script rounds the required square roots and moment bounds upward.

## From six projections to one polynomial

On the product with the new densities, each independent position still touches three columns. Conditional Hölder as in spreadH.md gives the upper bound ∑ⱼ log E_D exp(q|Δⱼ|²)/q. Bound each log by its argument minus one. At one column take the six role moment lists, two copies of each role with their own δ's. Multiply exponential generating series, or equivalently convolve the moment lists with binomial coefficients. Write z for this convolution. Average a real projection over the circle. Its even angular moment is binom(2i,i)/4ⁱ times the i-th power of the squared norm. Thus through N=120 the column bound before division by q is

    ∑_{i=1}^N (4qC)ⁱ z₂ᵢ i!/(2i)!.

For the remainder use 2^(−N−1) exp(2q|Δⱼ|²) and Cauchy against the six densities. Under the reference law the square of the exponential has mean at most

    exp(4qC·(6/5)B²) / (1−2·4qC·6·2σ²),    B=2(855+886+60).

Indeed all but the two centered raw terms have norm at most B before scaling by √C. Split the squared sum with factors 6/5 and 6. The remaining two-dimensional integral uses Gaussian linearization and directional proxy 2σ². The checker at q=6, K=10571 verifies positivity and a bound on the remainder of 2⁻⁴⁶ ∏(1+δₖ) using √(1+δₖ²)≤1+δₖ.

These are polynomials with nonnegative coefficients, symmetric under exchanging the two factors of a given role. For any degree-h monomial bound the product of its h distinct δ's by the average of their h-th powers. The total coefficient at that degree can be computed by setting the six variables equal. In the sum over j each position occurs once for each role, with equal weights within a pair, so the result uses exactly the uniform average over k at every positive degree. Including the constant term and the factor 512/q yields the polynomial in the statement. The normalizing factors Zₖ enter only once.
