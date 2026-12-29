# Allowing a T₃ tilt in the response branch without changing the pair on M

[The signed comparison](../universal/allseed.md) supplies the response estimates posed here under the weak lift and the two five-row matrix tests.

This is an interface to the remaining earlier moments on the weak lift. It uses exactly the 496 columns, five donors and pairedshape matrix hypotheses of imagehash.md with the existing M=[208,224) comparison in lastpair.md, no B₃ or V₃. Write Z for the energy of the 48 T₃ outputs from the L2 response and V for the **energy** of the eight T₃ outputs of row 9. Use s, t, θ=.096 as in tilt9.md, with t the rounded-up raw tilt per million. Write M₃(x) for the independent 128-word grid exponential moment of one whole T₃ output. The 40 donor outputs cost their usual allowance by imagehash.md. All statements refer to the original experiment restricted to the indicated hypotheses, prior to normalization.

Here is a sufficient target instead of Test 1. At each grade let u=sθ/t. In the λ=0 weak-lift comparison of linearphase.md, write the two branches before taking the paired average as branch 0 (center) and branch 1 (actual exterior). In each branch separate the T₂ images by outer Hölder exactly as there, with remaining **response** weight a₀=1 and a₁=.88. Here a denotes a weight only, distinct from the trace variables called aᵢ in that note. Require the same response upper estimate when the exponential in the response integral has an additional factor

    exp(r_Z Z + r_V V),

allowing its right side to be multiplied by

    (η¹²⁸ M₃(r_Z))⁴⁸ (η¹²⁸ M₃(r_V))⁸

before the outer powers. A zero tilt needs no density. The comparison is with the response term after dropping the centered T₂ image terms, before integrating the 45-product grid. The product readings needed for Z,V must still have their actual law through this point. In particular the observation of X₂ and earlier data alone does not make Z uniform. These tilts do not involve the L2 point and can be carried through the uniform O₂ estimate. This note **does not establish** the new response estimates.

## When any F[20:29] row is active

Use the usual two equal powers at M. In both branches take r_Z=u/.94. In branch 1 use r_V=u/.44 and in branch 0 use r_V=0. These factors precisely replace exp(s(Z+V)) since (.5·1+.5·.88)r_Z=u and .5·.88 r_V=u in the second equation. At the trace Hölder interpolation the enlarged moment gets power t/θ. The Z tilt can be kept on the M branch because the high pair in lastpair.md retains all of X₂ and **the full first 256 big slots**, which fix Z. V is not needed there. The two tilt bounds are .000105 and .000224.

## When all nine F[20:29] rows vanish

Use the existing M projection without retaining any further prefix. Let ω be the exterior weight, p=1−ω on M. On the higher opening region use ω=.65 throughout. In class order i=1,…,10 of pairedshape.py on the ordinary opening region take

    100ω = 63,63,63,62,62,60,60,55,64,63.

Apply the following three factors to the same original majorant after imagehash. Denote the two paired scores by D₀,D₁ including their raw trace and centered quadratic parts, so their exponential contribution was exp(t(D₀+D₁)/2). Write y for the coefficient of the M low energy before doubling.

    weight 1/2       exp(tD₁ + (t/θ)·.88 r (Z+V))
    weight ω−1/2     exp(tD₀ + (t/θ)·    r (Z+V))
    weight 1−ω       exp(tD₀ + y L_M/(1−ω))

Here r=r_Z=r_V=u/(ω−.06)≤.000201. Use the stated response comparisons in the first two factors, and no additional tilt for the last. Their weighted geometric product is exactly the desired expression. Hölder uses the same three weights on the earlier observations and prospective masks. Only the last factor requires applying the M marginal. Keep the M score measurable before the pair as before. The first two are ordinary exterior comparisons retaining all needed setup. At fixed exterior the same two matrix prices apply with total weights 1/2 each, since the additional scores are independent of the prospective L3 masks. Preserve the same active grade restrictions until their consequences are used in each factor. The internal exterior branch uses the ordinary center bound after dropping any unnecessary observations. Its untilted marginal is the same center bound used for the last factor. The common grid and mark prices outside M do not change.

In this case X₂[18] is identically zero, since it uses only the prescribed F products 20 through 28. Its ten T₂ images belong to the actual exterior and none are among the 62 donors. No condition on row 12 is needed. Leave the trace center unchanged. In branch 1 remove twice the mean 10·38528 from the image energy relative to its centered reference. The same centered image estimates still hold by padding the resulting sums with independent grid variables of mean zero. After interpolation and branch weighting this saves t·54.25·38528·10/10⁶. It is a fixed-root-input alternative. There is no union over active versus inactive F.

## Arithmetic

Use the missing() price of reflected.py at coefficient y/p and outer factor 16p instead of 8. The same upper arithmetic including the cutoff, unweighted Fourier estimates on the uniform M grid and tail applies since y/p<.003. Replace that single term by adding the difference to the already certified upper exponent. Every other C₀ and C₁ price has its former total weight. For an output with common tilt x on its contributing branches, add

    (s/x) log M₃(x) − log M₃(s).

The new density powers sum to at most one copy. This is a comparison to the old independent grid price, using its exact mean rather than assuming the previous rounded upper is attained. The script checks the inequalities for log M₃ using tilt9.py. The same preceding absolute exclusions are charged as in pairedshape.py with an extra 2⁻¹⁴⁰ for the additional experiments here. Run noM.py with its own directory, original/terminal, original/l3 and original/universal on PYTHONPATH. The summed estimate using the larger surcharge at each step plus a further 10⁻⁶ nats per summand for the polynomial comparison in [seedprice.md](../universal/seedprice.md) is below exp(−90.33)<2⁻¹³⁰. This calculation leaves the new response comparison and prior matrix hypotheses as conditions.
