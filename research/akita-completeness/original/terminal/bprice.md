# Paying the covariance trace in the self-normalized bound

Use the selected good law of energyS.md and selfgrad.md. Also remove E_Z>13,200,000 on that law. This costs less than exp(−102) by the last row of energyS.md and Markov, before subsequent amplification. This removal is for the bounded event. Let B here be the average over both orders of the **actual** total predictable covariance trace in selfgrad.md. We choose a different upper bound on that trace, so this is not a bound on every possible enlargement of B.

For 0≤v≤.006665,

    .06 log E 1_good exp(v B/.06) ≤ 139 v.

Run bprice.py after the checks of energyS.md and martcov.md. Thus, using t=.0351 in selfgrad.md and weights .19 and .06, respectively, one needs only the residual

    U=J₀ + J−Jₒ + .0702(A+F).

The log cost before the other .75 weight is ≤.19 log(1.01²) + v(139−192), with vU retained inside that weight. For example on any subevent U≤200 the total cost for v(J−192) is <.984. This example does not establish the U test. The result concerns only the ordinary v term.

## A weighted variance

Use nᵢ,gᵢⱼ,K and G of high4.md with the eleven donors. For any odd Fourier frequency let u be the unnormalized evaluation row applied after packing, and wᵢ=|uᵢ|². These weights are periodic with period four and sum to 224. Indeed in logical order the four weights repeat as

    1, 2+2 cos(πf/4), 2, 2−2 cos(πf/4).

To see this, the j=1,2,3 coordinates in the first half are differences of evaluations separated by 128−32j, while in the second half they are sums separated by 32j. Each singleton support count sᵢ is a sum of translates of the two physical intervals of length 16. Consequently its mean under wᵢ/224 and also its unweighted mean is 341/4. Both corresponding means of nᵢ=682−sᵢ equal n=596.75. By the chord between s=0 and 218 both means of G^nᵢ are ≤ℓ=(1−341/872)G^682+(341/872)G^464.

For the centered e of high4.md a bound on the variance of its evaluation divided by 224 is

    V*=.111 + .000000057 n (2K−n).

Use the weighted average of the absolute row sums of the uncentered second moment, by 2|uᵢuⱼ|≤wᵢ+wⱼ. In the interpolation of high4.md keep the constant term 4·.1612² G^(nᵢ+nⱼ) before replacing the pair of exponents by 928. The same slope .000000057 still works by that interpolation. Sum over j and average in i to get at most 4·.1612²·128 ℓ² for these constants. For the slopes use ∑_{j≠i} gᵢⱼ²≤nᵢ(2K−nᵢ), then concavity. The other terms cost at most 1/12+.102ℓ+.17 G^1364+126·.00011+.00074 by martcov.md. The non-slope total is <.111. This only bounds the variance in each packed evaluation direction, which is sufficient in the Frobenius trace. The stronger operator estimates of martcov.md must still be used in A.

## The averaged trace

In W(b) of selfgrad.md use V* in place of V, since each b_d is a sum of individual evaluation contributions. The low and middle cross term is unchanged. Bound 2.4√(b₀b₁)≤1.2(b₀+b₁). Use Young's inequality with h=.15 on the outer square. The resulting linear coefficients of b₀,b₁,b₂ are bounded by

    a=(1+h)23.2,   c=(1+h)(256 V*+1.35),
    d=(1+1/h)((1+1/ρ)V*+(1+ρ)κ),

where κ=42.5 K/65536 and ρ is √(V*/κ) evaluated at K=750 and rounded up to ten decimal places. This final fixed Young split makes all three coefficients affine in K.

For digit role i let Eᵢ be the actual physical energy of that role, and Mᵢ the physical energy of its conditional means. Use E_Z=∑ Eᵢ and M=∑ Mᵢ. In b_d the quartet weights have squared column sum 3.25, and summing the representative Fourier powers gives 64 times the physical energy. Every cell in column j serves as an other-row term for five different target rows. In the two orders it appears once as an actual value and once as its mean. Among all six roles (512r+j) mod 3 each occurs twice, and we omit the cell's own role. Hence with aᵢ=(a,c,d)ᵢ,

    B ≤ ∑ᵢ [896·64·3.25/(2·10¹²)] [2(a+c+d)−aᵢ] (Eᵢ+Mᵢ).

The low and middle means give M₀+M₁≤286720 using the bounds .5 and 1 in absolute value. The energy of the high mean is at most 1.04·512·17000²/65536+26·1024·224·.054² by energyS.md and Young. In particular E_Z+M≤15,900,000. Bound the coefficients at K=750 and apply the maximum slope to the last energy limit. The checker yields

    B ≤ 10⁻⁶(12.21 E_Z + 1.66 E₂ + 13.87 M) + .087(K−750)₊.

## The four moments

At s=7·10⁻⁶ use energyS.md for E_Z centered at 10⁷ with log cost 1.158. Both E₂ and M₂ have uncentered log cost ≤2. For the latter use Jensen on the conditional mean before taking the same high-only calculation. In that calculation use z=2s in the high part of energyS.md, omit the low part, and apply Jensen over the 512 pairs without the phase split. The coefficient of Nⱼ² is at most the previous r at s=7·10⁻⁶. Thus its unpowered log price is ≤1.188 from pairs() there. Include .02 for both comparison factors. All these uses drop the passing restriction and work on the corresponding donor grid. This conditional Jensen bound uses no reconditioning on the selected proposal.

Use weights .012, .002, .014 and .032 for E_Z, E₂, M₂ and (K−750)₊. Their sum is .06. At v=.006665 the first three slopes after division by the weights are at most s. For the last set q=.087v/.032. By the original prospective mask proxy and the single-frequency Gaussian calculation of signed4.md, the upper moment at q for (K−750)₊ is

    1 + 1.01·64 exp(−750q) (1−33.6q)^−11.

The excess above one uses only first-selection domination for the masks. Its log is <1.244. Adding 13.87·10⁻⁶ v·286720 for the remaining means and the reference contribution 122.1v gives total log price <139v. Interpolate with zero to cover the full interval.
