# A limit of the two-list middle comparison when translations are dropped

Consider the class of auxiliary laws allowed by the direct grid comparison alone. Keep the actual cohort positions, all 7+1{a<4} early and 5+1{1≤a≤4} late products on each cohort, the actual colex distribution of all prospective mask rows, and allow arbitrary translations independent of these masks. Require each early-late pair to be exactly independent uniform radix-16 grids before packing. There is a law in this class with

    Pr[R>1728] > 2⁻¹²⁸,       Pr[R>1768] > 2⁻¹³⁰.

Thus the stated marginal and shift assumptions cannot supply the 136-bit estimate by themselves. The example uses an auxiliary translation. It makes no assertion that such a translation or the repeated grids arise on the actual setup or on passing Akita paths. The other Stock response contributions, the setup structure and the passage indicators could be relevant to a proof. See dual.md for a tail estimate valid on the original law.

## Grids

For each part use a shared uniform grid on all core early rows 16 through 22 and a different independent shared grid on all core late rows 24 through 28. Here the rows refer to the L2 mask indices. Use distinct fresh independent grids on any additional rows. The wrapping cohort at a=4 uses independent halves. The chosen T₁ indices are all t<60 and all t∈[65,109) in the corresponding residue modulo eight. Each product separately is a complete grid. Every early-late pair has precisely its stipulated joint grid, including on the two halves together.

The actual row on offset i is floor((15808+128t+i)/1024), and the physical position is p=(448+128a+i) mod 1024. With weights w at j=(3p+1) mod 512 the total weight is 42400. The 64 cells at a=4, i<64 have total weight 1600. There use independent uniform translations modulo 256 so each middle energy has expectation 4816 even given the masks. On every other cell all twelve core rows are present. Additional rows come from 15,23,29 and their weighted mean count is exactly one over these 40800 units of weight.

## Counting the core masks

Let b be the sum of the seven early masks and c the sum of the five late masks. Consider the event that all twelve supports lie in the first 126 sites, all entries of b,c have absolute value at most two, and

    Σₜ (bₜ²+cₜ²) ≤ 108.

This event has probability above 2⁻¹²⁰. Every signed 31-subset of these 126 sites is in the actual colex prefix and costs 2⁻¹²⁹. For m=7 or 5 first count signed arrays with only the **total** number 31m of occupied sites prescribed over the m masks. On a single site the weight for k occupied rows and signed sum of absolute value u≤2 is

    binom(m,k) binom(k,(k+u)/2) (1+1{u>0}).

Use only integers of matching parity. Multiply the 126 site polynomials, marking k and u². The checker retains total k=31m and the possible sums of u² through 108. The integer radix 2^(136m) exceeds the unrestricted signed counts at every intermediate retained degree, since binom(126m,j)2ʲ is increasing through 31m. Convolve the two results at total square at most 108.

It suffices to divide the count for each m by 22^(m−1) to impose the individual support sizes. Indeed condition on the k and u at each site. The occupied rows on that site are a uniform k-subset, independently among sites, since every subset has the same sign count. The vector of row counts is most likely at all 31. To prove this, compare two rows of counts differing by at least two. Hold all other rows at all sites fixed. At sites where exactly one of the two is occupied, either choice has equal weight independently. Moving one occurrence toward equality increases the binomial coefficient. Sum over the held rows and repeat the balancing.

For each row count N its mean is 31 and its variance is at most 31(1−31/126)<24 by independence across sites and concavity. Only the first m−1 counts are needed. Put d=49/50. Jensen gives

    E d^(Σ(N−31)²) ≥ d^(24(m−1)).

The left side is at most the largest atom times (Σ_{j=−126}^{126} d^(j²))^(m−1). The sum is below 13 and 22 d²⁴>13. This proves the divisor uniformly at every conditioned profile.

## Translation and mean

In a cell with all core rows, add to a response rotation a translation 128+z, with z of probability

    |5+8 exp(iθz)+8 exp(2iθz)+5 exp(3iθz)|² / (256 · 178),   θ=2π/256.

One common z suffices. Its Fourier coefficients are the normalized autocorrelations of (5,8,8,5), positive through distance three and otherwise zero. The first exceeds .808. For the middle square translated by 128 the real cosine coefficients at 1,2,3 are positive and the first exceeds 26.1, by the cosine checks. The response without translation has a symmetric distribution even on the core event by sign symmetry.

Condition on the absolute core sums at every tap and the supports of any extra masks. The signs at the nonzero summed taps are independent fair signs, also across the two core sums and each additional mask. Indeed independently flipping every original sign at any one tap of one list preserves the conditioning. Use one vector v for each core sum or additional mask at a given rotation, incorporating its signed permutation. Put x=Σᵥ Σᵢ w′ᵢ vᵢ² for the pre-packing weights w′ of dual.md. The grids used for these vectors are independent within that cell.

Write P for the packing matrix. Its rows are orthogonal with squared lengths w′ᵢ. For each vector the raw arguments are Pᵀv, with absolute values at most four. The characteristic of a uniform letter is the centered characteristic times the phase from the mean −1/2. At harmonics h=1,2,3 the centered characteristic of each letter is positive, since the absolute harmonic argument is at most twelve. At h=1 it is at least exp(−.006539 y²) at a raw argument y of magnitude at most four. Thus the product of the centered factors is at least exp(−.006539 x).

The centered product is invariant under each tap sign flip. On a packing pair its two factors have arguments proportional to vᵢ+vⱼ and vᵢ−vⱼ, whose absolute values merely interchange when one sign changes. On a singleton this is immediate from the even centered characteristic. Thus one can average the mean phase alone over the independent signs. Its factors are cos(θh eᵢ vᵢ/2), where eᵢ is the row sum of P and eᵢ²≤2w′ᵢ. They are positive through harmonic three. At h=1 each is at least exp(−.000076 eᵢ² vᵢ²). Combining these results gives a first characteristic at least exp(−.006691 x) and nonnegative second and third characteristics.

In the average over all 128 rotations with normalized weights 1/224 or 2/224, each squared tap of any one vector contributes 7/4 times its value to x. Indeed in every cyclic shift the singleton positions span two intervals of 16 consecutive rotations each, covering eight of each residue modulo four. Thus over the 40800 units of weight on the core cells, the mean x is at most (7/4)(108+31) by the additional row count. By Jensen the expected weighted mean energy per cell over the full 42400, conditional on the core event, is at least

    4816 + (40800/42400) · 224 · .808 · 26.1 · exp(−.006691 · (7/4)(108+31)) > 4816+892.

Call the actual weighted mean excess above 4816 X. It is at most 9520 and R≥2X by the physical pairing and quadratic mean inequality. The conditional probability of X>b is at least (E[X]−b)/(9520−b) for b=864 or 884. Multiply by the exact lower bound for the core event. The script checks both claims as rational inequalities. Because the translations are independent of the grids and masks, at each threshold some deterministic choice of translations achieves at least this probability.

Run obstruction.py with universal and ../l3 on PYTHONPATH. The checker uses the existing exact cosine intervals, exponential upper bounds and integer counts.
