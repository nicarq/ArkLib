# Averaging all 126 outer products before the L4 matrix estimate

Keep [coherent.md](coherent.md) and its weak-lift hypotheses for the original fp32 experiment. There is no further rank or activity condition on F. One can remove **64 more T₂ products** from the matrix dependence on both branches. The matrices below have all 126 products of [outerbands.md](../universal/outerbands.md) replaced by means. Only the remaining 174 image readings are used. A second improvement prices arbitrary fixed linear scores and certain quadratic scores of these remaining images together with a choice of two response slopes.

The sufficient exterior moment below remains unproved. With that hypothesis the bounds on joint masses are exp(−91.17)<2⁻¹³⁰ for p₄<1/200 and exp(−76.96)<2⁻¹⁰⁸ for 1/200≤p₄<1/40, apart from the same earlier external charges. No trial or test is changed in the prover. Run [outerplane.py](outerplane.py) after coherent.py and the referenced calculations.

## Integrating the additional 64

On the good submeasure of outerbands.md integrate the first 62 T₂ products as in [imagehash.md](../universal/imagehash.md) and coherent.md. Use the restriction to the 174-reading marginal in the last section of outerbands.md for the seven image comparisons. Keep the remaining 64 of the 126 at first. The comparison uses the true first B₂ reading at each specified value, the substituted second reading and the usual correction for the first through the equality comparison. After that comparison both external fields are uniform, D₂ and the first four big slots suffice to reconstruct all the binary cells. The other high readings no longer enter the bits. The first B₂ comparison allows arbitrary translations at these readings and drops its setup exception after use.

No additional product touches M or X₃ row 9. Indeed the 126 indices are 10r+b for r in 0 through 11, 14, 15, 23 through 29 and b=4,…,9. Add 30 to obtain the tile with 64 tiles per X₃ row starting at row 6. In each of 62 tiles subtract one donor from imagehash.md. This leaves nⱼ=0,1,2 extra cells per column on respectively 112,288,112 columns. In particular the remaining 56 T₃ products, the low score on M and all earlier variables needed for the paired comparison are fixed when varying these 64. Any additional indicators depending on them can be dropped on the positive integral. The M comparison uses the same retained observations as before. The outer rank and seven-list exclusions are the same original bounded-event charges. In particular the common restriction for the seven lists uses only the remaining 174 readings.

At this point the total raw score is τ times the nonnegative quadratic q(z)=‖z‖²−μ‖Πz‖² of coherent.md, with τ=t/10⁶. Use the actual grade and opening-region choice of t. Take μ=0 for the unshifted estimate. **Before** the M Hölder step integrate the 64 remaining outer products on their common affine leaf. Extend them to the independent grid at the usual field density already in pairedshape.py. Here z=A c+Lx, with A using all 126 means, c the prospective L3 masks, and x the centered radix-16 letters of these 64 products. L depends on c. Its column blocks Lⱼ satisfy

    tr(Lⱼ Lⱼ*)=12152 nⱼ,     ‖Lⱼ Lⱼ*‖≤3844 nⱼ

in the weighted output metric, by [e4.md](e4.md). These follow respectively from the packing diagonal and 31 signs per mask, and the bound 31 on a convolution multiplier with both packing and weighting of squared norm at most two.

Put v=85/4, wⱼ=2τv·3844 nⱼ, lⱼ=1/(1−wⱼ), m=Σⱼ(lⱼ−1)/512. Define the corrected quadratic

    q*(y)=Σⱼ lⱼ ‖yⱼ‖² − d |T(l y)|²/(1+μm).

Then the upper bound for the grid average of exp(τ q(z)) is

    exp(τ v·12152·512 + g(t) + τ q*(A c)),
    g(t)=τ v·12152 Σⱼ nⱼ wⱼ/(2(1−wⱼ)) < .132.

To see this, first linearize the positive quadratic by a Gaussian. Each centered letter is the sum of four independent fair signs times 1/2,1,2,4 and has proxy v. Thus independent Gaussians of variance v give an upper bound. Write Q=I−μΠ and K=2τv L* Q L. The determinant price is −log det(I−K)/2. Dominate K by 2τv L* L and use −log(1−x)≤x+xw/(2(1−w)) for 0≤x≤w<1 on the separate blocks. This proves the two constant terms. Completing the square gives the remaining exponent as τ times

    max_b { q(A c+L b)−‖b‖²/(2τv) }.

Writing y=A c, increase this maximum to the one over independent cell increments δⱼ with cost Σⱼ ‖δⱼ‖²/wⱼ, requiring δⱼ=0 when wⱼ=0. Without the negative projection term the result is Σⱼ lⱼ‖yⱼ‖² at y+δ=l y. The penalty away from this optimum is Σⱼ ‖yⱼ+δⱼ−lⱼ yⱼ‖²/(lⱼ−1) on movable cells. The map T applied to independent increments of scales √(lⱼ−1) has product with its adjoint equal to 64m I on the real target plane. Minimizing the sum of the penalty and d times the squared evaluation therefore costs d|T(l y)|²/(1+64dm), by another square completion. This gives q* exactly, including the case d=0.

## The new pair and scalar charges

Define C* by q*(A c)/10⁶ after subtracting on each mask row the **unweighted-column** scalar 1.75 times the physical energy of that row of the substituted source in millions. These subtractions use no lⱼ. Define C₀* by the same rule using means on all 2400 image cells and then adding U, the fixed orthoprojector of coherent.md. Take C₁*=2C*−C₀*. The added U is optional, used to balance the two sign prices. It is known before the M comparison. Use B₀,B₁,B of coherent.md with these matrices. No positivity of either centered matrix is needed.

The first constant τ v·12152·512 restores exactly the previous mean energy on these 512 cells since v·12152=54.25(4816−56). Thus the center a₀ of [pairedtrace.md](../universal/pairedtrace.md) stays unchanged. In the exterior trace treat these 512 energies as 4816 each, still taking a₁=2a−a₀. The centered image terms now use only 1392 cells. The same independent centered image upper bounds with 1904 cells apply by padding. The g(t) charge remains outside the sign prices. This replacement comes before any trace interpolation and before splitting off M, so neither wⱼ nor g(t) suffers the doubling of the reflected trace. No additional occurrence of the field density is required.

## A family of image scores

Let u be either .12 or .06. Write θ=.096, s=54.25 θ/10⁶ and h=14s/u. In the remaining 1392 image cells use the logical radix-16 digits dᵢ with ordinary physical weights wᵢ in {1,2}. Here wᵢ is unrelated to the temporary column parameter above. Set xᵢ=dᵢ−mᵢ, where mᵢ is the mean under the uniform digit law tilted by exp(h wᵢ dᵢ²). On the inactive F alternative of [noM.md](noM.md) set xᵢ=0 throughout the ten structural products of X₂ row 18 to keep the separate trace saving there. Take vᵤ=23 at u=.12 and 25 at u=.06. For **any** fixed probability law π on real vectors b in this digit space put

    Jᵤ(x) = (u/2) log ∫ exp(⟨b,x⟩−(7vᵤ/2)‖b‖²) dπ(b).

The law can be chosen separately per grade, mark choice and estimate before observing the random exterior. The point mass at zero gives Jᵤ=0. To target a quadratic take any fixed 0≤D<I and a centered Gaussian of covariance D(I−D)⁻¹/(7vᵤ). This gives

    Jᵤ(x)=u xᵀD x/(28vᵤ) + (u/4) log det(I−D).

Adding 2Jᵤ/u to the exponent in the separated image integral costs nothing beyond its old independent centered image estimate. Indeed, by positive integration fix b first. Use the seven lists of [together.md](../universal/together.md) restricted to the 174 products, with Hölder weights 1/7. The tilted independent digit for a given site now has precisely the parameter h wᵢ. Under a further arbitrary linear field its variance is at most exp(128h)·85/4≤vᵤ. To prove this, remove the quadratic tilt at the same linear field and take the old mean as center in the second moment. The density ratio is at most exp(128h) and without quadratic tilt the four signs are still independent, with individual variances at most one. Integration of the second derivative of the centered log moment proves proxy vᵤ. Therefore each coordinate costs at most (7bᵢ)² vᵤ/2 beyond its independent centered energy price, before the power 1/7. For any other structural zero, the actual score is −h wᵢ·21.5−7bᵢmᵢ before this power. The check |mᵢ|≤.6 and .6²/(2vᵤ)≤h wᵢ·21.5 gives the same bound, using also nonnegativity of the grid log price. Thus no observation of which openings vanish needs to be retained. The seven powers give exactly the compensating norm in Jᵤ. The common image density and inactive-row saving are unchanged.

## Sufficient moment on the smaller exterior

Use the notation of coherent.md for bᵢ, ω, ε, θ and t, and use ν on the remaining exterior after the 126 replacements. Write χ for the full centered response statistic of [linearcombo.md](../universal/linearcombo.md), known on the M marginal. Use either a single line below with fee zero, or both lines with the indicated fees.

| λ | u | Δ | fee |
|---:|---:|---:|---:|
| 0 | .12 | 0 | .45 |
| 1.5 | .06 | 6.37 | 1.05 |

Set

    R = B + g(t) − bᵢ + min_lines { fee − (t/θ)(λχ + Jᵤ(x) − Δ) }.

Require ∫ exp(R/(ω ε)) dν ≤ 1 per grade, ordered marks and tier estimate as in coherent.md. This condition does not involve any of the 126 actual outer products, the prospective L3 masks or any setup-weighted signed expectation. The pointwise condition R≤0 also suffices on any retained exterior event. No assertion about the probability of this condition follows from the scalar checks.

Partition by a minimizing line, breaking ties deterministically. The partition may be retained on the ordinary exterior and dropped before the M integration. For its line put X=(t/θ)λχ and Y=(t/θ)Jᵤ. In the M factor use shift X−B₀. In an ordinary factor of type k use

    X+2kY+(B−X−Y)/ω−Bₖ.

The weighted sum of these shifts is zero, since the total weight of type one is 1/2 and the total ordinary weight is ω. After the mask estimates and interpolation at ε the required moment pays for B−X−Y beyond bᵢ−g(t)−fee−(t/θ)Δ, with the usual scaling by 1/ω. Only X and 2kY are left for interpolation to θ. In the type-one image branch the Y term gives exactly 2Jᵤ/u as above. X gives the scalar slope λ on both traces. In particular no partition indicator enters a signed comparison.

At λ=0 use [renyiphase.md](../universal/renyiphase.md) as before. At λ=1.5 use [activity.md](../universal/activity.md) with the scalar cutoff and the signed comparison of linearcombo.md. Its two response weights are 1 and .94. Preserve the noM.md Z,V assignments in the exponent before separating the images, so type-one response rates decrease by the factor .88/.94 and the resulting grid prices can only decrease by convexity from zero. This applies also with the common reduction of T₃ rates in coherent.md. The averaged trace ceiling 13.40 is 7.03+Δ. The image adjustment is on a different Hölder branch, and the old image estimate still applies there. The change from the 1904-cell expression was only deletion of independent centered terms in its upper bound. The scalar comparison's additional exclusions are charged once at 2⁻¹⁴⁰. Fees sum in probability with exp(−.45)+exp(−1.05)<1. This proves the stated conditional bounds.

## Numerical check

[outerstats.py](outerstats.py) takes the same runs directory as coherentstats.py. The three block Grams and evaluation vectors group columns by nⱼ. Multiply each Gram and evaluation vector by lⱼ and apply the extra inverse square root of 1+μm to the evaluation vector. The determinant and inverse diagnostics are those of coherent.md with the fixed +U transfer. Pass one or more saved outputs to [outercheck.py](outercheck.py) to check the mask prices using the componentwise maxima. This includes g(t) and the fee .45, thus testing the first line with zero image score even when both lines are allowed. The upper-price calculation uses rational arithmetic from the supplied thousandths. The recorded matrices come from floating point calculations on actual binary values and are illustrative only.
