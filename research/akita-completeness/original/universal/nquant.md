# Even moments for first-eighty translations

Under nshift.md, take either of its donor assignments. The following are individual lower bounds on the negative log₂ tail of the weighted translation norm at fixed k with j=(3k+2) mod 512 below 80. They use the weak root lift only and apply before any L2 selection. Use nmom.py and nquant.py in the same folder. No assumption on the rank or support of F is needed.

    k       16…25    0…15   341…351   170…175 or 352…367   176…191   192…196
     7000    6.00    5.97     7.56           6.47            7.51      6.98
    10000   19.15   19.08    22.94          20.65           22.85     21.83
    12000   30.17   30.08    35.52          32.08           35.42     34.02
    15000   49.72   49.64    56.63          50.92           56.63     54.83
    20000   85.76   85.99    93.49          83.47           93.90     91.56

The corresponding maxima over all eighty have at least .24,13.92,25.08,44.51,78.72 bits of tail respectively by the union bound. Use nshift.md at 33000. The table reaches 35 bits at 12000 for 27 of 80 pairs and leaves a shortfall for the other 53.

## A directional even moment

Let ξ contain all 30 independent prospective masks and fix a real vector u. Put σ²=(21/80)‖u‖². By the colex estimate of ../l3/shape.md the entire function

    M(z) = E exp(z⟨u,ξ⟩)

has modulus at most exp(σ²(Re z)²/2). For p≥1 and σ>0 apply the circle coefficient formula at radius sqrt(2p)/σ. This gives

    E⟨u,ξ⟩^(2p) ≤ (2p−1)!! σ^(2p) C_p,
    C_p = (p!/p^p) exp(p/2) Σ_{j≥0} (p²/16)^j/(j!)².

Indeed the angular mean of exp(p cos² θ) is exp(p/2) times the displayed sum, by expanding the two exponentials in the opposite characters exp(±2iθ) and keeping equal powers. The zero-σ case is trivial. In coeff, terms through j=p+31 plus one further copy of that last term suffice because subsequent ratios are at most 1/16. Exponentials are rounded up before the final upward fixed-point conversion. This argument uses no coefficientwise ordering of the subgaussian series.

## The matrix calculation

Use G=AAᵀ and notation t=T', s=T'', l=l', x=L for the trace and norm bounds in nfixed.md. They satisfy x>l>0. For a standard real Gaussian g independent of ξ, apply the directional result at u=Aᵀg and then integrate g on both sides. The (2p−1)!! cancels, giving

    E‖Aξ‖^(2p) ≤ C_p(21/80)^p E(gᵀGg)^p.

For all integers i≥1 the two chords for λⁱ give

    tr Gⁱ ≤ t l^(i−1)+s(xⁱ−lⁱ)/(x−l),

by exactly the projection argument for the trace of f in nfixed.md. In the identity

    E exp(z gᵀGg)=exp(Σ_{i≥1} 2^(i−1) tr Gⁱ zⁱ/i),

these inequalities do give coefficientwise upper bounds, since every coefficient in the exponent is nonnegative. Substitution gives

    (1−2xz)^(−s/(2(x−l))) (1−2lz)^(−t/(2l)+s/(2(x−l))).

There is no requirement on the sign of the second exponent. The i-th coefficient multiplied by i! equals u_i given by u₀=1, u₁=t+s and, by differentiation,

    u_{i+1}=[2(x+l)i+t+s]u_i − 2xi [2l(i−1)+t]u_{i−1}.

Thus the tail at threshold n is at most C_p u_p(21/(80n²))^p. The script chooses one p by a floating calculation, then recomputes the bound by the exact integer recurrence and an upward division. Any p≥1 works. No signs of floating-point residuals are used as mathematical bounds.

## Joint quantiles

Use the nshift estimates with quantile index i/4 for i=1…64,68,72,…,648. Allocate .24, .24, .51 times 2^(−i/4) respectively to the energy, unweighted and E-weighted frequency tails. The chosen spectral mask grade satisfies g≥i/4+7, so its failure costs at most 1/128 of that tail. The grade-180 energy failure may be included in the exterior 2⁻¹⁶⁸ charge. Thus the joint test at this index has failure at most 2^(−i/4). Use the running maximum of the moment upper bounds, clipped at one, and charge one to the residual. Integer fourth-root ceilings of the dyadic survival probabilities give a dominating step law. Finally use the convex endpoint envelope argument of nprice.md at the listed knots in whole, with E normalized by 224 times its number of cells. The common density and earlier exclusions are unchanged from nshift.md.
