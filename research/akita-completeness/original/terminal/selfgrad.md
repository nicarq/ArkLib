# A terminal-direction exponential estimate with no individual peak limit

Use the measure and hypotheses of martcov.md. We give a replacement for both of its prices, without any bound on an individual Fourier peak or any cap on the final Gram radius. The first part applies to any square-integrable finite martingale in a finite-dimensional real Hilbert space. In the application it concerns the ordered off-diagonal response blocks Jₒ of gramprice.md.

## Polynomial factors and Gaussian averaging

Write H=H₀+∑ Δₖ with H₀ fixed at the initial information and Eₖ Δₖ=0, where Eₖ conditions just before step k. Let Cₖ=Eₖ Δₖ Δₖᵀ be the predictable covariance operator. For fixed t>0 the following estimate holds with Jₒ=‖H‖², J₀=‖H₀‖² and

    B≥∑ tr Cₖ,    A≥∑〈H,CₖH〉,    F≥∑〈H,Δₖ〉₊²,
    T=J₀+B+2t(A+F).

Then E exp(t(Jₒ−T))≤1. In A the covariance is evaluated in the terminal direction. Only the matrix Cₖ is formed by conditional averaging. In particular it would be incorrect to substitute Eₖ〈H,Δₖ〉² for the quadratic form here.

Fix a vector g and put xₖ=√(2t)〈g,Δₖ〉 and P(x)=1+x+x²/2>0. The conditional expectation of P(xₖ) is 1+t〈g,Cₖg〉. Multiply the factors P(xₖ) exp(−t〈g,Cₖg〉) over k and include the initial multiplier exp(√(2t)〈g,H₀〉−tJ₀). By iterated expectation the integral over paths and an independent standard Gaussian g is ≤1, since the Gaussian average of the initial multiplier is one.

Now hold a whole path fixed and shift the Gaussian to mean √(2t)H. The Gaussian change of density and Jensen applied to log give a lower bound on the log integral over g by the shifted expectation of the log integrand minus t‖H‖². The quadratic subtractions give −t∑ tr Cₖ−2t²∑〈H,CₖH〉. For a real μ and any symmetric a,

    E log P(μ+a) ≥ μ−μ₊²/2.

Indeed if μ≥0 use

    P(μ+a)P(μ−a)=(1+μ)²+(a²−2μ−μ²)²/4

and log(1+μ)≥μ−μ²/2. If μ≤0 the defect q(x)=x−log P(x) is nondecreasing on the whole real line since q′(x)=x²/((x+1)²+1)≥0. Thus E q(μ+a)≤E q(a)≤0 by the μ=0 case. For an optional direct derivative bound, q′(x)≤1.21 |x| follows since |x|/(x²+2x+2)≤|x|/(|x|²−2|x|+2)≤1/(2√2−2), by |x|²+2≥2√2 |x|. The estimate above uses only monotonicity. All expectations here use Gaussian a.

Take μ=2t〈H,Δₖ〉. The sum of the linear terms, including the initial multiplier and the change of density, is 2t〈H,H₀+∑ Δₖ〉−tJ₀−t‖H‖²=t(Jₒ−J₀). The defect costs at most 2t²F. Exponentiate and average over the paths. This proves the claim. One can also use the sharper cost ∑(μ₊−log(1+μ₊)) in place of 2t²F.

## Specialization

At the frozen data of martcov.md use the same replacement by exact means until the relevant k is exposed. H denotes the final off-diagonal response matrix, including the subtraction of 23X. For each step k use its three linear maps L_d and the bounds b_d of that note. Use a_d≥‖L_d*H‖ evaluated at the final H instead of the previous matrix. Let

    W(u)=(√(22u₀+(256V+.15)u₁+2.4√(u₀u₁))+(√V+√κ)√u₂)².

Take B=∑ W(b), A=∑ W(a²) with coordinatewise square and F=∑〈H,Δₖ〉₊². Both bounds follow from the same covariance estimates of martcov.md. The bound for A is the corresponding scalar estimate for arbitrary direction, valid pointwise for every terminal H. In Fourier coordinates the scalar 〈H,Δₖ〉 is

    4 ∑_{d,f} Re(conj(δ̂_d(f)) c_{d,f}),

where δ̂ is the unnormalized evaluation of the packed actual digit minus its packed mean, and c uses H and the predictable other rows as in martcov.md. The two orders k increasing and decreasing may be averaged in T by Cauchy or convexity. At any shared column distinct rows have strictly increasing k, so in increasing order use the actual other row for s<r and its mean for s>r, and reverse these choices in decreasing order. The same rule holds at row boundaries.

Returning to the actual selected subprobability gives

    E 1_good exp(t(Jₒ−T)) ≤ 1.01².

This uses exactly the comparison and selection costs of martcov.md once. The comparison may be made after restricting the left side by any further indicator, without including these restrictions in conditional covariance calculations. No T₂, B₂ or endpoint comparison is required. The proof pays the fluctuation term only. It does not condition away any retained T or J−Jₒ price.

For example set t=.02666. On any further event satisfying

    J₀≤45,   B≤108,   A+F≤60,   J−Jₒ≤170,

one has T≤156.1992. At fixed 0≤v≤.006665 and Hölder weight .25 the log price on that event for v(J−192) is at most

    .25 log(1.01²)+.006665(156.1992+170−192) < .90.

Indeed first separate v(Jₒ−T) by Hölder and interpolate with zero on the original subprobability. The rest of the integrand then has weight .75. More generally one may keep the residual v(T+J−Jₒ−192) in that integrand. This is only a sufficient test. No probability of its complement follows, and any operator tax must be handled separately.
