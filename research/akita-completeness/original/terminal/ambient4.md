# A finite sufficient test for the four earlier-source moments

Use the matrix A and Z_h(T) of all4.md. The calculation here eliminates summation over all selected supports and signs. Its matrix, lattice, and elementary symmetric function inequalities concern the earlier frozen source only. The accompanying C++ files are numerical diagnostics for the sufficient test. They do not certify floating values as exact or establish an unconditional probability estimate.

## Matrix quantities

Let N=1536, m₀=372, G=AᵀA, B=G−diag G. The simultaneous cyclic action of rotating all sites negacyclically by four preserves B since the output weights have period four. This orthogonal action has 32nd power −I, so a real invariant eigenspace has even dimension (take determinants). Take two orthonormal top eigenvectors as columns of U, with common eigenvalue λ>0. Write
    K=λUUᵀ, d=max diag K, R=B−K+diag K,
    H=(B−K+dI)₊, o=‖H‖, F² ≥ max_S tr(R_S²).
Here positive part is spectral, and the subscript S on a square matrix means its principal restriction to the support. In particular H≥R, H is PSD and HU=dU. The easy F² bound used by ambient4.cpp is computed as follows. At each i sum, over the twelve input rows, the largest 31 of the 128 values Rᵢⱼ² in that row. In each input row take the maximum of these sums over its 128 possible i, multiply by 31 and sum over rows. This covers every allowed support. Require λ≤24 million and o≥d>0. For the chosen h,T require (4/3+h)To<1. Set T₀=97·10⁻⁹ and require 2T₀o<1. The following diagonal bounds are needed
    uᵢ ≥ [H(I−2T₀H)⁻¹]ᵢᵢ.

Write Dᵢ=Gᵢᵢ−Kᵢᵢ and C=603000000. For fair signs the energy on S is
    Σ_{i∈S} Dᵢ + εᵀK_S ε + εᵀ R_S ε.
This identity uses the zero diagonal of R. The diagnostic replaces C inside the sums by C′=31(tr G−2λ)/128 for numerical scaling and adds T(C′−C) at the end.

## Two-dimensional Gaussian lattice

Use sites z=(2i,2j) with |i|,|j|≤28 and ‖z‖²/2≤1700. Put
    b=√(2Tλ) U z,    weight(z)=4 exp(−‖z‖²/2)/(2π).
For every sign vector supported on S,
    exp(T εᵀK_S ε) ≤ exp(.031) Σ_z weight(z) exp(b_Sᵀ ε).
To see this, complete the square, displacing the standard two-dimensional Gaussian by a vector of norm at most √(2Tλ·372)<42. In one dimension the sum of translated Gaussian density values on the even lattice, multiplied by two, has Fourier expansion
    1 + 2 Σ_{k≥1} exp(−π²k²/2) cos(πk y).
Indeed its period-two Fourier coefficients follow by summing intervals and integrating the normalized Gaussian, and the series converges absolutely. The absolute nonconstant sum is at most 2r/(1−r), r=exp(−π²/2)<.00720. The product of the two one-dimensional lower bounds exceeds .971. Every omitted point has norm at least 58 and distance at least 16 from the displaced center. Its Gaussian density is bounded by exp(−64) times the same normalization with half the exponent. The sum of these latter widened Gaussians times four is <3 by the same Fourier formula with variance two and a factor of two for normalization. Thus retained mass exceeds exp(−.031). This proof only uses the positive original sign integrand. Applying Minkowski in the support Lʰ norm allows a separate estimate at every lattice site.

## Signs at a fixed site

For i in all 1536 sites define mᵢ=tanh bᵢ, V=I−diag(mᵢ²)/3. Tilt each fair sign on S by bᵢ, producing mean mᵢ and extracting cosh bᵢ. Each centered tilted sign is subgaussian with proxy Vᵢᵢ. In fact concavity of log cosh(√x) at bᵢ² gives
    log cosh(bᵢ+y)−log cosh bᵢ−mᵢy ≤ (mᵢ/bᵢ)y²/2.
Use the continuous limit at zero. For 0<x<1, arctanh x ≥ x/(1−x²/3) follows from 3ᵏ≥2k+1 termwise. Hence mᵢ/bᵢ≤Vᵢᵢ.

Replace each centered sign by its variance-proxy Gaussian, one coordinate at a time. This dominates the exponential quadratic since R_S has zero diagonal. The determinant from the Gaussian integral is bounded by exp(γ) with
    γ=F²(−log(1−2To)−2To)/(2o²).
Indeed tr(√V_S R_S √V_S)=0, its largest eigenvalue is ≤o and its squared Frobenius norm ≤F². The ratio (−log(1−x)−x)/x² is increasing for x<1 by the integral remainder.

For a symmetric matrix J and positive diagonal W with I−2T√W J√W positive definite, define L(W,J) by
    T yᵀ L(W,J)y = sup_v { T(y+v)ᵀJ(y+v) − vᵀW⁻¹ v/2 }.
If J is PSD this equals the form of T√J(I−2T√J W√J)⁻¹√J. Gaussian completion of squares gives the remaining mean exponent T m_Sᵀ L(V_S,R_S)m_S. Increase R to H, pad m_S by zeros and allow v on all 1536 sites. Thus this exponent is ≤ T yᵀ L(V,H)y with yᵢ=mᵢ 1{i∈S}. These comparisons need no Gaussian determinant for the leading plane.

## Product-weight support average

Raise the site bound to power h. Extract exp(hγ), then use site weights
    wᵢ = (cosh bᵢ · exp(T(Dᵢ−C/372)))^h.
The first 2⁹⁸ colex supports in a row are covered by two disjoint families:
* Choose 31 from [0,126).
* Choose 30 from [0,123) and force site 126.
This follows from binom(126,31)<2⁹⁸≤binom(126,31)+binom(123,30). Use the original denominator 2⁹⁸ for both contributions combined. No probabilistic renormalization of the larger cover is made. The rows are independent before weighting.

Within each choice of family per row, the optional selections have law proportional to the product of the wᵢ. The row partition function Z is the elementary symmetric coefficient of degree k in the optional weights times any forced weight. For an optional site its probability πᵢ is wᵢ times the elementary symmetric coefficient of degree k−1 with that site deleted, divided by the degree-k coefficient including it. For forced or absent sites use one or zero. The code computes these numerators by reversing the coefficient recursion.

Let μᵢ=mᵢ πᵢ, and Σ be diagonal with entry mᵢ²/2 on optional sites and zero otherwise. Under the product-weight law y−μ is subgaussian in every direction with proxy Σ. For the indicator vector, the Hessian of its log partition function in log weights is its covariance, still under arbitrary further positive weights. Its off-diagonal entries are nonpositive by elementary symmetric coefficient log concavity on deleting the two sites. Explicitly the sign is the sign of eₖ eₖ₋₂−eₖ₋₁² for the remaining weights. This follows also by convolving the log-concave two-term sequences (1,wᵢ) successively, since in the adjacent two-by-two determinant the constant, linear and quadratic coefficients are nonnegative for any positive log-concave input sequence. Row sums vanish since the count is fixed, and the diagonal is ≤1/4. Hence the operator norm is ≤1/2 by absolute row sums. Integrate the Hessian bound twice and scale by mᵢ to obtain the claim.

## Combining the residual charges

Put L=L(V,H). Gaussian linearization of exp(hT yᵀ L y), followed by the support subgaussian bound, costs at most
    det(I−2hT√L Σ√L)^(−1/2) exp(hT μᵀ L(V+hΣ,H) μ).
The identity in the exponent follows by successive Gaussian completion or the defining supremum. The two quadratic penalties for shifts with variances V and hΣ combine to the penalty of V+hΣ, coordinatewise. All denominators are positive by the following bounds.

Let e=max mᵢ², a=1+(h/2−1/3)e. Then V+hΣ≤aI and 2Tao<1. The determinant matrix subtracted from identity has norm at most
    z*=hTo e/(1−2To(1−e/3))<1.
Indeed its norm is the maximum generalized Rayleigh quotient of 2hT√H Σ√H against I−2T√H V√H. For each unit vector write z=‖diag(m)√H v‖²≤eo. The quotient is ≤hTz/(1−2To+2Tz/3), increasing in z. Its numerator trace in the original determinant is at most hT Σ_optional mᵢ²uᵢ since L≤H(I−2T₀H)⁻¹. The determinant log cost therefore splits by row as
    f = (hT/2) Σ_optional mᵢ²uᵢ · (−log(1−z*)/z*),
with the ratio one at zero.

For the mean exponent, set q=hTd/(1−2Tad), r=hTo/(1−2Tao). The operator hT L(V+hΣ,H) is dominated by hT H(I−2TaH)⁻¹, equal to q on the leading plane and at most r elsewhere. Since b lies in that plane, use the additive row terms
    p = q Σ_row μᵢ² + (r−q) Σ_row (μᵢ−β bᵢ)².
Any one β common to all rows and families works. The code uses β=.246/√(1+‖z‖²/1500). This establishes an upper bound without conditioning on the support event whose probability is being paid.

## Final finite test

For each h,T an upper bound on Z_h(T) is
    exp(.031+γ) Σ_z weight(z) ∏_{rows} [(Σ_{two families} Z exp(p+f))/2⁹⁸]^(1/h).
Each term uses only a fixed full matrix and elementary symmetric polynomials. This is a deterministic sufficient test; it does not involve rejection, later images, or searching supports. A failed sufficient test would not disprove the desired bound.

From this directory on macOS, run
    bash matrix4.sh 5904 "$RUNS"/iid*-{1,fresh}/L3_n0_input.i8 > classify4.log
with RUNS the recorded paired experiment directory. The shell script builds the matrix and moment programs in a temporary directory. Each output line gives a file label, λ, 31 tr(G)/128, d, F, o in millions, and the four natural-log estimates. The largest observed values in the 24 nominal iid records were 8.7544, 7.6619, 5.5794 and 3.4911, below 8.8, 7.75, 5.9 and 4. The only diagnostic inputs are the X₃ files. These numerical checks are not interval-certified. They provide no probability bound on the matrix hypotheses across other earlier inputs or setup histories.
