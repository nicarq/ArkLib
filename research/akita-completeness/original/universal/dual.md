# Real nonlinear middle moments from a comparison at the Fourier taps

Fix an input, an ordinary query and a passing root before setup. Work on the fresh law of outputlaw.md through L1 success and one prospective L2 proposal, without conditioning on these successes. Write Mₚ for the second digit energy of the actual integer response at physical cell p, with the periodic extension on failed proposals. Use weights wⱼ=60 for j<240 and 25 otherwise. The paired statistic R in spectralbase.md uses Mₚ+Mₚ₊₅₁₂ at j=(3p+1) mod 512.

Take a single part of mask.md, split at the wrap as usual. Use any m separate full marginal comparisons there, or two lists of e early and l late rows with the pair comparisons of orbits.md. The lists, rows and good leaves are chosen as in weightedlow.md. No term of the other rows has to be held fixed in any grid comparison. The estimates below are on their common good submeasure and omit their exclusions.

The following estimate bounds the **actual weighted RMS probability**. It does not reach the required 136-bit price. In particular it can remove part of the middle test and retain the joint test of B and an intermediate range of R. It does not price B.

## Moment inequality for all rotations

For a mode h of the response part modulo 256 write rₚ for the number of nonzero labels in cell p and t for their sum. Write r=rₚ for a nonempty cell. All occurrences below of a label count its rotation once after collecting powers. At each nonconstant mode average the prospective masks first and take absolute values. The arithmetic-geometric mean over the chosen rows bounds the remaining product by an average of powers of a single conditional characteristic, or a product of two powers in the two-list case, exactly as in bipartite.md. Taking its own marginal before L1 passage costs at most 1.001 in field-to-grid density. Keep this single common factor outside the frequency sum. On the comparison grid write φ for the conditional characteristic of a single mask acting on the packed independent digit cells of a row, with that same mask used on the entire part.

For m one such power, let C denote a colex cylinder with n optional sites, k selected and mass a_C. With fixed grids, discard forced cosines in absolute value and apply Maclaurin to the optional cosines. If bⱼ is the coefficient of tap j in the output character and θ=2π/256, then

    |φ_C|ᵐ ≤ ∏_{optional j} exp[−mk/(4n) · (1−cos(2θ bⱼ))].

Indeed 1−|cos u| ≥ (1−cos(2u))/4. Each factor is the characteristic at 2θbⱼ of an independent integer Uⱼ, a symmetric random walk for a Poisson number of steps of mean mk/(4n). Take Uⱼ=0 elsewhere. This identity follows by the exponential series. The right side is nonnegative, so averaging over the raw digits now gives an upper bound by the expectation of the product of absolute raw-digit characteristics.

Let G=.993612. Each uniform digit costs at most G to the power min(dist(x,256ℤ)²,192) at an argument x, checked on all 256 residues. At a packed position i in a cell put

    vᵢ = Σ_{nonzero hⱼ in this cell} ±hⱼ U_{j−i mod 128}.

Only the negacyclic signs are suppressed. As in group4.md, before the packing transpose give this position the price

    G^(w′ᵢ min(4 dist(vᵢ,64ℤ)²,48)),

where w′ᵢ=1 on the 32 packing singletons and 2 on the 96 paired positions. Indeed the packed arguments are 2vᵢ. On a pair the two raw arguments are their sum and difference. If either costs exponent 192 it covers the pair. Otherwise take their centered representatives and use the sum of squares identity on their half-sum and half-difference, which are representatives of the packed arguments modulo 128. This step works when any number of the rotations share a packed pair.

Each independent U occurs in at most t such prices, including all cells. By applying Hölder with exponent t to one independent U at a time, the expectation of the product is at most the product of the t-norms. This is the read-count form of Finner. The number is t even with the packing pairs, since the transpose has already been removed. This permits retaining every rotation, without a surcharge for the displacements 32, 64, 96.

## A one-dimensional calculation

For q=t or 2t take a real function K_q on ℤ/64 with nonnegative normalized Fourier coefficients, K_q(0)=1, majorizing G^(q min(4 dist(x,64ℤ)²,48)). For q≥10 use that last function itself on the checked range. At q<10 use

    a=G^(48q),
    K_q(x)=a+(1−a)(1−c_q(1−cos(2πx/64))/2)^128,

with 10⁴c_q the q-th positive entry of SLOPE. The coefficients are nonnegative by expansion. The checker verifies pointwise majorization for q<10 and the signs of every Fourier coefficient for the larger q used. It rounds both the function and the cosine transform outward.

For one label h set

    D_q(h)=Σ_{j mod 64} K̂_q(j) exp[−mrk/(4n) · (1−cos(2πjh/64))].

At a packed position with weight w′ take q=w′t. Its price raised to t is at most K_q(v). Expand K_q in Fourier modes. At each mode the U in this position are distinct, with nonnegative real characteristics. Hölder in the probability weights K̂_q with exponent r bounds the expectation by the product over its r labels of D_q(h)^(1/r), using 1 where the corresponding tap is unavailable. Each label visits exactly n optional taps across the 128 positions, at most 32 on packing singletons. Thus for n≥32 write

    L_C(h)=max(D_t(h),D_{2t}(h))^32 · D_{2t}(h)^(n−32).

Use L_C=1 after the first six cylinders. The grid integral of |φ_C|ᵐ is bounded by the product over all labels of L_C(h)^(1/(rt)). For a mixture of cylinders, Minkowski on the m-norm and Hölder over the t labels on the cylinder probabilities give

    E_grid |φ|ᵐ ≤ ∏_{labels h} B(m,r,t,h),
    B(m,r,t,h) = (Σ_C a_C L_C(h)^(1/(rm)))^(m/t).

This handles odd as well as even m. For two lists use B(e,r,t,h)B(l,r,t,h). Distinct grids are needed only for one cross pair at a time.

## Arithmetic for centered squares

Use X(z)=2d₁(z)²−43, Z=Σᵢ wᵢ X(zᵢ)=2M−9632 within one cell, with rotation weights 1,2,2,2 repeated. On a uniform auxiliary cell the second moment of Z is A=629408. Write W=Z²−A. For a target even exponent k on a weighted sum of W, fix a count t from 0 to 2k. At each possible r compute the absolute Fourier sum for Z^d (d≤2k) at exactly r nonzero labels, using the product of the displayed label prices. This is bounded as follows.

For one scalar of weight one take the exponential generating series in degree d with coefficients

    E_uniform X^d + u Σ_{h≠0} |Fourier(X^d)(h)| ∏_{m in list} B(m,r,t,h).

All uniform scalar moments used are nonnegative and checked exactly. Nonzero multiples of 16 in this transform vanish by summing the character across each interval of length 16 on which the digit is constant. Take the product of 32 such series and 96 with the degree variable doubled. The coefficient marked by uʳ upper bounds the requested sum by convolution and the triangle inequality. Use r=0 without any marked coefficients. It computes the exact uniform moment, since all constant terms are nonnegative integers.

For Wʲ apply the binomial formula to Z²−A. Use the exact signed constant coefficient at r=0 before taking its absolute value, so W has zero constant. For r>0 replace −A by A. Make a series of these cell bounds with the usual factorial denominators in j and ordinary powers in the mark r. For each cell p multiply the j-th coefficient by w_{(3p+1) mod 512}^j. Multiply the series over the cells of the part, retaining degree k and mark t. Sum over t and multiply by k!. This bounds the absolute frequency sum of the weighted k-th power with the indicated prices. All convolutions are binomial with nonnegative entries and outward rounding. No independence of the observed response cells is used.

After multiplying by 1.001 take the k-th root and divide by four. The result u for a part bounds the k-norm of Σₚ w_{(3p+1) mod 512} ((Mₚ−4816)²−A/4). By Minkowski the bound over all parts is the sum of the nine u. As (x+y)₊²≤2(x²+y²), R>b forces the sum inside this norm to exceed 10600(b²−A). Markov gives the stated bounds. For one-cell norms use the same formula for Z^d with t=r, sum over r and divide the d-th root by two.
