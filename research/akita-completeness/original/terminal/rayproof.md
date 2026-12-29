# Paying the leading eigenvalue by a scalar average

Use either Full comparison in colorproof.md with a designated earlier X₂ donor row b and density at most 1.01 as in ../rank/donor.md. Use the separate first L2 selection factor 1.01 and the usual earlier comparison exceptions, applied first to bounded events. For this argument use the independent binary comparison grid of B₂,V₂. Its grid density is already in the earlier calculation. Keep the L2 opening point independent during the donor comparison. Use Δ=1.5 on the first six rows. All statements below intersect the actual fixed-request experiment with the indicated tests. They do not establish the incidence of every retained test.

## Replacement tests

Use G, B=G−Δ and G′=B₊ in millions as in shiftcert.md. In the complex block of the first frequency group corresponding to roots with indices 1,65,129,193 let x be the following fixed unit input direction. Use only frequency 1 and assign the entries

    (5/8,5/8,5/8,5/8,5/8,5/8,1.05,1,1,1,1,.53),

normalized to Euclidean length one. Let P=I−xx* on this group, r=‖PBx‖². Form B₀ from the same data replacing the low digits in rows 0 through 5 by packed logical means on j<510, **except** at j=8b through 8b+7. Do not replace any additional cells. Require only

    largest eigenvalue of PBP ≤5,    x*B₀x+r/17 ≤23.55.

As in colorproof.md form H by subtracting the designated leading plane of group one from G′. Use one of these two options, fixed in advance.

1. Require ‖H‖_F≤47 and ‖H‖≤7.
2. Require ‖H‖_F≤46.5 and the scalar tests v+.88o≤3 of colorproof.md for the other fifteen groups. Keep the colorproof.md definition of V for those groups, so their tests do not omit the eight donor-opening positions from the low replacement.

Neither option requires a bound on the actual leading eigenvalue. Both give joint probability below exp(−92) for the same event as colorproof.md. Here the compression and r are actual matrix values. In particular it would be incorrect to assert that the replacement tests are independent of the varied digits.

## A scalar exponential

Let μ be the largest eigenvalue in group one of G′. By the Schur complement or the eigenvector equations, if μ>22 then μ≤x*Bx+r/17. Indeed the complementary resolvent has norm at most 1/(μ−5). The complementary eigenvalues after removing the leading one are bounded above by 5 by interlacing, also after the positive part. Put

    u=6(5/8)²/(6(5/8)²+1.05²+4+.53²),  δ=1.5u,
    Z=x*Bx+δ,  Z₀=x*B₀x+δ,
    y=2·22·112·(7/4)uz/10⁶,   d=1−y.

Here z≥0 is the slope with y<1. Conditional on the comparison laws with one fresh prospective L2 proposal, the following estimate holds:

    E exp(z(Z−Z₀/d)) ≤ d^(−170).

To see this use the same three classes j mod 3 as colorproof.md. For each class the squared mass of x at the two low rows is u/3. At that single frequency the output weight is exactly 7/4 because the output is a pure Fourier mode with constant modulus. The varying real and imaginary parts at each selected column therefore have proxy (7/4)·22·112u/(3·10⁶) per real direction. Use Hölder with powers three and the noncentral Gaussian integral as in colorproof.md.

For clarity, fix a class and vary only the donor positions feeding its selected low occurrences. The checker verifies disjointness from the other Z₂ positions in that class. All other rows of X₂ are held fixed. The only opening coordinates that could change are in j=8b through 8b+7 by Stock.openingTrace and Stock.foldParts. The entire columns there are common in Z and Z₀, contributing a nonpositive difference. Drop these columns **before** fixing the translations. Other fixed positions in the same class also cost at most one. The T₂ values have been replaced by means and the comparison binary cells are independent. These facts permit the indicated Gaussian integration. In particular neither the original opening values of donor b nor the original suffix are being fixed under a variation that changes them.

With K=23.55 define

    L(z)= z ((K+δ)/d−δ−24) + 170 (y + y²/(2d)).

On the tested event, Z₀+r/17≤K+δ. Thus when μ>22,

    μ−24 ≤ Z−Z₀/d + (K+δ)/d−δ−24.

The expectation of exp(z(μ−24)) restricted to the tests is therefore at most exp(−2z)+exp(L(z)). We used −log d≤y+y²/(2d). By Markov on the second branch alone the event μ>33 costs below exp(−120) at z=24. These are grid prices, before the factor 1.01². The indicators are used pointwise then removed for the positive estimates.

## The leading lattice with a fixed tangent

Retain μ≤33. For the lattice of plane4.md choose **the same tangent with nominal λ=24**, whether or not μ≤24. Its vector is β·24√(2T)az in the two-dimensional plane coordinates, where here z denotes the lattice vector and a=1/(1+2β·24(T−t)). The negative square is upper bounded by this tangent for any true eigenvalue. The scalar tangent term uses the nominal λ only. The term β‖b‖²/2 in the heat bound uses the actual μ, since ‖b‖²=4T μ R a² for radius R=‖z‖²/2. Thus the sole change to the finite-site log price is

    θ (μ−24),    θ=2βT R a².

Sum up to R=420. Beyond this use the trivial price 41 and λ≤33 in the tail proof of dualcert.md. The reciprocal there exceeds .30 so the tail costs at most 41·64 exp(−.26·420), including the lattice normalization which is below one.

For option 1 take f=7 and all steps 40,…,120. For option 2 take the three f tiers 10,11,14 and step ceilings 100,90,70 of colorproof.md. The trace bounds are 1454+2f in option 1 and 1439+2f in option 2 by shiftcert.md. In option 2 the stronger scalar test gives respective operator exceedance prices 60 exp(−m), m=17,39,122 by the same colorproof.md computation. These are before any earlier comparison factors. Use the f=10 tier without any discount. The next two tiers have m=17 and 39 respectively. Beyond f=14 charge 41 times the last probability. The tests defining v and o may be removed separately in the exponential estimates and in the operator estimate after using their respective implications.

On a tier with m=17 or 39 use Hölder with h=2 or 4 on the leading price, respectively. Its integral multiplier at one site is at most

    exp((4.1−m)(1−1/h)) [exp(−2θ)+exp(L(hθ)/h)].

This uses 60<exp(4.1) and subadditivity of the hth root. For undiscounted tiers take h=1. The step used at each lattice site is chosen in advance of all data, so the minimum over the finite exponents is valid.

Apply the common earlier density once, then add the independent lattice tail and the common exception exp(−94). Equivalently cap the entire later conditional probability before making the earlier X₂ comparisons, and drop the cap on the dominated grid. This avoids applying exceptional selection and rank terms to unbounded tests. The base comparisons involving T₂, T₃ and binary data are already included in the per-site rates. The extra errors for the earlier donor itself still have to be accounted for in the common history budget.

Run python3 -B rayproof.py after colorproof.py. The four checked totals have log below −92.13. The arithmetic uses only rational inequalities for acceptance.
