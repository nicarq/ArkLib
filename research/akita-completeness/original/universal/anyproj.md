# A low-digit angular prior without native surjectivity

Work in the unmodified honest experiment, original/StockSource.lean and StockFold.lean. Fix any query, input and returned root proposal. Take any c<256 and **one whole 128-site low response cell** formed from the actual L1 response in column c, before packing. In X₂ these are precisely cells with global address 48c+ℓ, 0≤ℓ<16. No quotient or boundary column is omitted.

Count the slots u=256b+c in [16768,28032) for which 8(u−16768) mod 11 ≤2 and native block floor((u−16768)/11) is nonzero. Let J be any entry of the first column below no larger than that count. Every all-active request permits J=12 at every c, **irrespective of native rank or placement**. This is a local support condition, not a rank assumption. With X the physical packed polynomial of this one low cell, f any odd frequency, and U the corresponding independent logical radix-16 cell after packing, one has the following bounds on the unnormalized reached measure.

* For every direction θ and |s|≤s₀,

      E 1_reach exp(s Re(e^{iθ} X(f))) ≤ 1.002 E exp(s Re(e^{iθ} U(f))).

* In particular E 1_reach exp(t |X(f)|²) ≤ A. By convexity the same bound holds with |X(f)|² replaced by any fixed weighted average of these squared evaluations, with nonnegative weights summing to one and the same applicable J. It holds across columns, frequencies and arbitrary correlations. This removes the native lift from a low-plane spectral prior such as the one needed on N₊. It is a different numerical bound and does not by itself eliminate the L3 norm or donor-grid conditions.
* Moreover the joint low digits at any r of the eight positions in each of the sixteen residue classes modulo 16 in this cell are dominated by 1.001 times independent uniform radix-16 letters.

    J       s₀       t           A       r
    4       .06      .000042     1.79    1
    6       .09      .000063     2.10    2
    8       .12      .000084     2.83    2
    10      .13      .000091     3.20    2
    12      .15      .000105     4.33    3

These claims concern margins. They do not hold as stated conditional on other setup observations or on the masks. The r=3 comparison concerns 48 **logical letters**, not the 48 whole response columns in tracecut. Run anyproj.py with the original l3 folder on PYTHONPATH.

## A frequency envelope

Replace L1 selection by the prospective proposal at cost below 1.000000002 from carry/argument.md. Extend the low digit by reduction modulo 16 on all integer responses, retaining agreement on passage. For a nonnegative test of this cell discard unrelated indicators first. In the Fourier expansion on (ℤ/16)¹²⁸, take the L1 mask average at fixed setup. For a fixed frequency array keep the absolute values of only the J indicated mask factors. Hölder over the original prior gives the product of their Lᴶ norms. Each individual characteristic is real by sign symmetry and J is even.

Every indicated slot uses eight of the ten lower planes of 256 distinct scalar words, all within one active native product. The product is individually uniform by marginal.md, regardless of any correlations with the other packets. Thus each nonnegative Jth moment admits a comparison at density η²⁰⁴⁸ to the centered 32-bit grid, giving independent uniform [−4,3] letters in that entire slot. The product of the J density factors after taking roots is still η²⁰⁴⁸. Together with stopping this is below 1.0001.

On this grid realize the Jth power by J copies of the mask acting on the **same** slot. Let B be their sum. Across the sixteen residue classes modulo 16 the grid integrations are independent at fixed B. Let m≥1 be the number of classes carrying nonzero frequencies, and write q for the eight frequencies at one such class. Let 2ᵈ be its additive order. Write χ(q,B) for the grid characteristic in that class. Use Hölder across the m classes to bound the product average by the product of (E |χ|ᵐ)^(1/m). The letter characteristic has modulus zero at nonzero even frequencies, and at most .641 at odd frequencies by the exact geometric sum. Thus if W counts nonzero entries modulo 16 of the transpose signed convolution of B with q (padded to length 128), then

    |χ|ᵐ ≤ (αᵐ)^W,    α=.641 for d=4, α=0 otherwise.

Use 0⁰=1. We may upper-bound E (αᵐ)^W using **any** even j≤J copies for each d,m separately. The function with values 1 at zero and αᵐ elsewhere has nonnegative Fourier coefficients on ℤ/16. Its product over all positions does too. At a Fourier monomial the expectation over B is a real single-mask characteristic to the Jth power, hence bounded above by the corresponding jth power. This argument does not assume monotonicity of a realized convolution.

Take 80≤n≤120. Retain n consecutive tested entries, dropping all others. They depend on at most n+7 consecutive mask taps, including cyclic wrap. On these taps dominate each support by independent Bernoulli bits with p=.245 at density

    D_l=max_i binom(128−l,31−i)/(2⁹⁸ pⁱ (1−p)^(l−i)),   l=n+7.

This counts all completions of a fixed restricted pattern. With independent signs the j-copy tap sums are now independent modulo 2ᵈ with maximal atom a(j,d) computed by the walk in atom. Divide q by 2^(4−d). The n-by-(n+7) coefficient matrix has an invertible minor modulo 2ᵈ. Indeed mod two, the first odd coefficient gives a distinct leading tap in each translated window, and n+7≤128 permits a linear order after unwrapping the common arc. Signed wraps do not affect the minor modulo two. For any k of the n tested entries, requiring each zero has probability ≤a(j,d)^k by fixing all taps except k pivots. Expanding the product of αᵐ+(1−αᵐ)1{zero} gives the class factor

    F(m,d) = min_{j,n} [D_{n+7}^j (αᵐ+(1−αᵐ)a(j,d))^n]^(1/m).

This is a bound on the mth root just described. It is independent of the row, so the outer J factors with powers 1/J preserve this bound. The zero frequency array costs one. guess selects n by a floating trial but verifies each upper root by integers and rational operations.

## Summing the tests

For r selected sites in a class there are 2^(rd)−2^(r(d−1)) frequency vectors of order 2ᵈ. For fixed m, multiply the sums of those counts times F(m,d) over the m active classes, then sum over the active sets. The script verifies that the total over m≥1 is below .0005. Fourier inversion and the density above prove the r-site assertion.

For the directional exponential let vᵢ be the real coefficients in the exponent on the logical cell, including s. Divide by its independent-grid expectation. The nonconstant scalar Fourier coefficient at h then has modulus

    |sinh(vᵢ/2)| / √(sinh²(vᵢ/2)+sin²(πh/16)) ≤ |vᵢ|/(2|sin(πh/16)|),

using |tanh x|≤|x|. In one class the sum of normalized products at exact order 2ᵈ therefore costs at most

    (1+S_d |s| w)^8−1,   S_d=Σ_{h=1}^{2ᵈ−1} 1/(2 sin(πh/2ᵈ)).

Indeed include all nonzero arrays of order dividing 2ᵈ, then apply arithmetic-geometric mean. Here w bounds the rms of the eight projection coefficients of that class, before multiplying by s. In the packing formula of terminal/fixed.md the last four coefficients rotate the first four by a quarter turn. Thus w can be taken to be the corresponding |bₐ|/√2. The sixteen values up to permutation have upper bounds 1.307,1,.708,.542 each four times. Multiply each d-cost by F(m,d) and sum over d. The elementary symmetric polynomial of degree m in these sixteen costs sums over the active sets. The sum over m≥1 is below .001 by envelope, giving the claimed factor with density included.

## Angular consequence

The centered real projection of U has directional proxy 2380 and its mean has squared modulus at most 3584 by highraw.md. Integrate the directional estimate against an independent two-dimensional Gaussian of covariance 2tI, restricted to radius s₀. For |X(f)|≤500, completing the square shows that this restricted integral is at least

    exp(t |X(f)|²) (1−exp(−(s₀−1000t)²/(4t))).

The upper bound after enlarging the integral on the grid side is 1.002 exp(t·3584/(1−4760t))/(1−4760t). For the complement, |X(f)|≤958 by 64·14336<958². Use 32 equally spaced real directions, retaining at least .995 of the modulus in one. The directional bound gives a tail at y of at most 32·1.002 exp(s₀(60−.995y)+1190 s₀²). Integrate against the increasing exponential of the square above 500, including its initial value times the tail at 500. The total exponent t y²+s₀(60−.995y)+1190s₀² is convex, so the exponential can be bounded by the larger endpoint. The resulting sum is checked in angular.

For replication put this note and anyproj.py next to universal/highraw.md. From original/universal run `PYTHONPATH=../l3 python3 -B anyproj.py`. The only imported numerical dependency is original/l3/certificate.py. The checks use rational bounds from sin_range, cos_range and exp_up. The numerical floating root in root is only a starting guess and the candidate values are verified by integer powering. The angular column is rounded upward to hundredths. The density test includes stopping once. Only marginal.md's initial unit argument, the packing calculation of terminal/fixed.md, the colex support count of early.md, and the indicated stopping comparison are imported as mathematical facts. These are written checks on the original law and do not claim a Lean theorem.
