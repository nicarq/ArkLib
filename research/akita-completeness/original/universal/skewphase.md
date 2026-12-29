# Two-site characters in the weak-lift phase sum

Use [activity.md](activity.md) with the hypotheses of [renyiphase.md](renyiphase.md) and [variablephase.md](variablephase.md). The comparison, 43-opening checks and seven early-row marginals remain the same. At phase totals T=95,110,135,155 use price(T,n) of [skewphase.py](skewphase.py) in place of the activity phase log, before multiplying by the external weight r and adding the .071 allowance. As before n counts active prescribed rows of X₁, rounded up to at least 20. This concerns only the earlier phase factor.

## One hit

Let c,c′ be independent signed colex masks, v=c−c′, and let j be the number of active positions in a monomial. Set y=Gʲ with G=.993612. For a single occurrence at a site, the exponent in the jth moment is the sum of vᵢ² with 32 weights one and 96 weights two. These weights are permuted by the chosen site. The checker computes w[a] as the number of colex supports containing the first a positions. This is the maximum count at size a by the exchange argument of [shape.md](../l3/shape.md).

After the sign average, take out y¹²⁴ as in renyiphase.md. At each support site let u and z denote the two indicators of inclusion. A site of weight one gives the factor 1+A(u+z)+Buz and a site of weight two gives 1+Cuz, where

    A=1/y−1,     B=(y⁻⁴+1)/2−2/y+1,     C=(y⁴+y⁻⁴)/2−1.

All coefficients are nonnegative. In the product of these polynomials use common formal variables u,z. A monomial uᵃzᵇ uses a different position for each u and a different position for each z. Thus its probability multiplier is bounded by w[a]w[b]/2¹⁹⁶, zero if either degree exceeds 31. For the first 32 sites take the coefficient of uⁱ as

    binom(32,i) (A+Bz)ⁱ (1+Az)^(32−i).

For the remaining sites take the ordinary binomial in uz. The function odd(j) applies these rules with upward rounding, multiplies by the removed factor, caps at one and takes the 2jth root. It first rounds y up in the original expectation, which can only increase the answer. Use the better of this and the previous singleton kernel.

## Two hits

Suppose the frequency vector comes from two occurrences with no cancellation. With identical site it is twice a singleton up to sign. With distinct sites a distance d apart modulo 128, the jth moment at one covered cell has integrand

    ∏ₖ y^(bₖ(vₖ ± vₖ₊d)²),

where the bₖ are the same 32 and 96 weights in cyclic order, and signs include the negacyclic wrap. For d=64 the two edges in each pair have opposite relative signs and the same weight, so the exponent is twice the weighted singleton exponent. The kernel after taking the 2jth root in either case is therefore at most odd(2j)².

For every other d all cycles have length divisible by four. Relax the support prefix and the two cardinalities by a common positive fugacity t. On the five possible local values −2,…,2 the generating weights for v after the sign average are

    p=(t²/4,t,1+t²/2,t,t²/4).

Indeed each original support incidence carries t, and a sign has probability 1/2. Multiply the total sum by 2⁻¹⁹⁶ t⁻⁶². Restricting to the admitted support pairs gives the exact expectation and the remaining terms are nonnegative.

The sum on a cycle is the trace of a product of matrices with entries √(pₐp_b) y^(m(a±b)²), one per edge of weight m. Either sign gives the same singular values by reversal of the column order. For the minus sign call this real symmetric matrix K_m. For four consecutive factors the nuclear norm of their product is at most the product of their Schatten 4-norms. Indeed split into two pairs and apply Frobenius Cauchy to the trace against an arbitrary orthogonal matrix. The Frobenius norm of each pair is bounded by the product of its Schatten 4-norms by Cauchy on the two Gram matrices. Group each cycle in fours and use submultiplicativity of the nuclear norm. Thus an upper bound before the root is

    2⁻¹⁹⁶ t⁻⁶² tr(K₁⁴)⁸ tr(K₂⁴)²⁴.

The checker expands these two traces with integer coefficients after multiplication by 256, then uses a trial t with rational evaluation. Take the larger of this kernel and the coincident or antipodal kernel, and cap by the old kernel for general nonzero frequency.

## Regrouping

In the notation of activity.md split its mass u into .987 t²/2 for two active occurrences and the balance for three or four. Here t=T/336 again. Use respectively the new two-hit kernel and the old general kernel, raising each to the number of covered rows before adding the terms. The inactive price and the singleton averaging over replicated early masks are unchanged. Moving any excess of the two-hit mass into inactive terms is still valid by the predesignation in renyiphase.md. Each of the three kernels is replaced by its own maximum in a size interval. The checker redoes the plain and replicated estimates, including the ordering of the ratios for the coverage bound. The resulting tables are in thousandths and use just the seven-factor count argument of activity.md. With n=20 omit those factors, using the plain estimate also available at the zero-coverage entry. The prefix error remains below exp(155)·2⁻¹³⁰⁰, well within .071. Run the script after sixphase.py and its dependencies.
