# Removing all mask-row block square tests at L4

Use [velocity.md](velocity.md), including the two matrices, both activity cases and the averaged tests in [balanced.md](balanced.md). **Delete both requirements involving tr Sⱼ².** The only part retained from the combined test is its existing implication

    avg ‖DΔ‖² ≤ 72/17.

The upper spectral limits, paired bounds on tr R² and upper compressions on P stay unchanged. Neither an individual block nor their sum needs a square estimate beyond the global tr R² bound. The result applies on the original law for every earlier history satisfying the other hypotheses. It does not price their failures. The two resulting joint bounds are exp(−90.84) and exp(−75.72), sufficient on doubling. Run [countheat.py](countheat.py) and [countlift.py](countlift.py) after velocity.md. The scalar calculation is detailed in [countheat.md](countheat.md).

## Integrating the cardinality restriction

Consider one row before any selection. Write x for its mask and b for the entire linear argument including other rows held fixed. The quadratic is xᵀHx/2 where H=2τS, τ=t on unmarked rows and τ=t/(1−γ) on marked rows as in [rowanchor.md](rowanchor.md). Thus H is exactly the corresponding principal block of 2tR. The plane and contrast have been linearized separately. We have

    diag H=0,      H ≤ wI,      w=2tf,      H ≥ −rI,      r=√(tr H²/2),

the last inequality by signed-shift pairing. Choose the first u in .65,.70,…,2.50 with c=u²≥r. The global bounds ensure such a choice, as shown below. Write

    B=H+cI,       e=min(.00065,.00104/(1+.283c)²),
    A=.020+.048 r²,       L=.63²(w+c)/246.

At any tested activity a=.250,.255,…,.320 let X have independent coordinates of probabilities 1/(1+a), a/(2(1+a)), a/(2(1+a)) at 0,1,−1. We claim

    E exp(bᵀx+xᵀHx/2)
       ≤ exp(adj(a)/12+A+L) E exp(bᵀX+XᵀHX/2+e‖b+BX‖²/2).

To see this, take the two covering families of [envelope4.md](envelope4.md), each with N optional sites and required count k. For the first use N=126,k=31. For the second use N=123,k=30 and a compulsory sign on site 126. Introduce an independent Gaussian G with covariance B. The joint weight of a fixed mask value X and G before integrating G, apart from the independent prior, is

    exp((b+G)ᵀX−c‖X‖²/2).

Use the independent prior on the optional sites and a fair sign on the compulsory site when present. Outside the expectation pay a⁻ᵏ(1+a)ᴺ/2⁹⁸ to restore the original weight under the count restriction. At fixed G, the independent tilted optional occupancies have odds

    a exp(−c/2) cosh(bᵢ+Gᵢ).

Their count probability is at most F of the sum of their variances by envelope4.md. With v(y)=y/(1+y)² define

    h(z)=log F(N v(a exp(−c/2) cosh z))−log F(N v(a)).

Since F is a positive exponential integral, log F is convex. Thus after extracting F(N v(a)), the count charge is at most exp of the average of h(bᵢ+Gᵢ) over those N sites. The count restriction can now be dropped in this upper bound.

Integrate in the opposite order. At fixed X the exponential above shifts G by BX and gives the factor exp(bᵀX+XᵀHX/2). Each individual variance of G is c. By countheat.md, the new mean of the averaged h is at most A+e‖b+BX‖²/2. Its log moment exceeds its mean by at most L. Indeed |h′|≤.63 by [quartic.md](quartic.md) since the derivative of the inner log variance has modulus at most one. The average as a function of independent standard Gaussians therefore has squared Lipschitz constant at most .63²(w+c)/N. For a smooth bounded function g of Lipschitz constant d, Gaussian integration by parts on independent standard vectors Z,Y gives

    Cov(g(Z),j(Z))=∫₀¹ E ⟨∇g(Z),∇j(sZ+√(1−s²)Y)⟩ ds

by differentiating the interpolated product expectation. With j=exp(λg) this is at most λd² E j for λ≥0. Integrating the centered log moment derivative through one proves the d²/2 charge.

The remaining exponential in X is convex separately in every coordinate, since H has zero diagonal and the extra quadratic is positive semidefinite. Fill missing optional positions by independent sites. Use F(123v(a))≤(126/123)F(126v(a)). Combining the two resulting laws gives site 126 activity at most 126a/(123(1+a)³)≤a, so convexity again allows the full prior. This gives the stated adj charge including the pin and padding.

## Removing the extra square

Use a sitewise log envelope K+d y+p y²/2 for log E exp(yXᵢ) and denote the desired final envelope by K′+d′y+σy²/2. Here K,d and their primed versions can vary by site. For a simple price take σ from the list in plainprice.py and p=σ−2/1230. Both K and d vanish in each envelope. For the zero-fee .2625 trial use activity .320 and pay its adj separately. For the angular price use

    σ=.283,      p=.27855,      ε₀=.00108.

Use the quadratic tangent at the base field y₀ to g(y)=log E exp(yXᵢ) with curvature p, and as final envelope the tangent to g(y)+ε₀ y²/2 there with curvature σ. The former bound follows from g″≤1/(4(1−a²)). Use ε₀ in the angular gradient and polynomial of velocity.md. The earlier projection clips are unchanged.

Replace the independent coordinates in the last row expectation by Gaussians of mean d and variance p at charge ΣK. In fact the interaction H+eB² has nonnegative diagonal. At each site linearize its diagonal term by a real Gaussian and apply the sitewise envelope. This gives the substitution by positivity. The final integral is finite by the determinant bounds below.

Ignoring determinants, the Gaussian log integral is

    ΣK + sup_z ( bᵀz+zᵀHz/2+e‖b+Bz‖²/2−‖z−d‖²/(2p) ).

It is bounded by the same expression at the primed parameters with e=0 and p replaced by σ. Indeed the loss from evaluating that latter supremum at z is at least ‖v‖²/(2(1/σ+c)) for v=b+Hz−(z−d′)/σ. Maximizing the extra square minus this loss over v reduces the sufficient inequality at each coordinate to

    2(K′−K)+(z−d)²/p−(z−d′)²/σ ≥ q ((z−d′)/σ+c z)²,
    q=e/(1−e(1/σ+c)).

For the simple price this is a scalar coefficient check. In the angular case put z=g′(y₀)+u. The left side becomes

    (1/p−1/σ)u²+2(ε₀/σ)u y₀+ε₀(1−ε₀/σ)y₀².

The right side is q times the square of (1/σ+c)u+(1−ε₀/σ+c j)y₀ with j=g′(y₀)/y₀ in [0,p]. The checker verifies positive semidefiniteness at both endpoints, which suffice by convexity.

## Determinants and total price

Set σ₀=.283. The eigenvalues of p e B²(I−pH)⁻¹ are in [0,.01]. Indeed the upper bound

    σ₀·.00104 ((w+c)/(1+σ₀c))²/(1−σ₀w)

suffices and uses only the two endpoints of the c range. Thus the determinant price above the Gaussian with covariance p and original interaction H is at most

    p e (128 c²+(1+pc)² tr H²/(1−p w))/(2·.99).

This follows by the log series and the exact trace expansion of B²(I−pH)⁻¹ using tr H=0. Increase the base covariance from p to σ in the original determinant by the same zero-trace property. These comparisons hold for every b. Hence one can iterate the row substitutes as in rowanchor.md, using the original marked powers. All additional costs before those powers are nonnegative, so they can be counted in full.

With T the paired bound on tr R², put X=2t²T and Z=12·.18+1.35X. The average across signs of the sum of r² is at most X. In particular each r²≤2X≤2.50⁴. The grid gives c²≤.18+1.35r², so the analogous average sum of c² is at most Z. The extra log price beyond the original Gaussian substitution, apart from the activity fee, is therefore at most

    12·.020 + .048 X + .63²(12w+√(12Z))/246
        + σ₀(128·.00065 Z+2·.00104 X/(1−σ₀ w))/(2·.99).

Use Cauchy on the average sum of c. For the simple options add adj(.320) as in balanced.md. The pricing of each sign can use its own valid bounds before taking this average, so only the paired tests are needed. No choice of u in one sign depends on the other sign.

The checker replaces the cut cost in balanced.md with this bound, using the separate diagonal cost at 72/17. It applies the available log saving individually to each part, profile, opening region, grade and step, taking the minimum over matching endpoints before multiplying that term in the sums of roleprice.md. It keeps the .001 allowance there and the same exclusions as velocity.md.
