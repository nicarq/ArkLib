# A deterministic earlier sign tilt

Use fullray.md with opened.md. One can choose all 3840 sign coefficients in advance, independent of the entire setup and history. The five-donor and Full comparisons still apply to Q and P. No estimate on any X₂ row mean is needed for this version. In particular this is an alternative to the normalization calculation in maskaverage.md.

Put m=L(M₀) in the notation of maskaverage.md. For each X₂ row r use a weight λᵣ equal to the mean over k∈[1024r,1024r+1024) of the following numbers.

* 0 for k≥30536
* −17/256 for k<12288 with floor(k/16) congruent to 2 modulo 3
* 1 elsewhere

Thus the high Z₁ plane uses a logical nominal value 8.5/256 and the other non-padding planes use −1/2. These are design choices for the exponential predictor only. No mean condition is imposed on the actual data. Write ℓ₀=Σᵣ λᵣ ⟨m,cᵣ⟩. Then

    M = D exp(Q−P+3ℓ₀−1.777)

has reached good price at most 1.01². The table and exceptions of fullray.md apply with R=(W−1−exp(u)M)₊. For example under the fullray.md premises at the reference opening and u=6.5 the residual condition E[1_eligible R]≤268 suffices. If S=0 a sufficient pointwise condition is

    3(μ−x*Gx) + P−3ℓ₀−log D ≤ 74.323.

Indeed apply the conditional donor estimate, then integrate D over the point. For a prospective L2 row put aᵢ=cosh(3λᵣ mᵢ). The sign expectation on any support is the product of aᵢ on that support. Starting at L=2⁹⁸ and k=31, take the largest j with binom(j,k)≤L. Charge the degree-k elementary symmetric function of a₀,…,aⱼ₋₁ multiplied by the already fixed factors. Subtract binom(j,k), fix j and continue at k−1 until L=0. This partitions the colex prefix exactly. Divide by 2⁹⁸. Multiplying these expectations across 30 rows gives less than exp(1.777), verified in proxy.py. The calculation upper rounds cosh using its first seven terms and twice the first omitted term since the squared argument is <.1. This proves the claim including both external 1.01 factors. The resulting coefficient norm squared is less than 1.6424.
