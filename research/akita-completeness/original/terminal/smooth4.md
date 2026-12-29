# A sharper heat bound without a projector-spread hypothesis

Use the scalar colex envelope of envelope4.md and notation of plane4.md. Take a=.27, p=a/(1+a), q=p(1−3p), m=.2391, β=m+2γ, γ=1/1230. For the convolved scalar summand F(b) at variance v=2tHᵢᵢ≤2, including γ where present, let h=F′(b). Write F₀ for the **unsmoothed** summand at zero. Then

    F(b) ≤ F₀ + (p/2+γ)v + [q/8+(m−p)²/4]v²
              + β b²/2 − (h−βb)²/(2β).

The last square absorbs the entire heat gradient term as in plane4.md. This improves the coefficient at large b even though the pointwise derivative bound with m in place of .2461 need not hold.

## Gaussian reweighting

First omit the square. The ordinary summand dominates the increments from the pinned or absent ones. Let Y be normal with mean b and variance v, D=1+mv, w=v/(2D), r=a exp(w)/(1+a exp(w)). Jensen applied to (1+a cosh Y) exp(−mY²/2) and completing the square give

    E log(1+a cosh Y) − log(1+a)
     ≤ m b²/2 + C(v) − m b²/(2D) + log(1+r(cosh(b/D)−1)),
    C(v)=(mv−log D)/2 + log(1+p(exp(w)−1)).

The last two terms in the first line together are nonpositive. Indeed for all real x the script checks

    exp(mD x²/2) ≥ 1+r(cosh x−1).

To verify this, split 0≤v≤2 into intervals of length 1/2000. Use D at the left and r at the right, both increasing. Since w<1, the exponential at w is bounded above by its degree-ten Taylor sum plus twice the next term. Compare coefficients of y=x² through degree fourteen. The last difference is positive and each subsequent ratio of the left coefficient to the right increases by the factor (2i+1)mD from degree i to i+1. For the truncated difference divide by y. Substitute y=z/(1−z) and multiply by (1−z)¹³. The Bernstein coefficients on [0,1] are precisely the resulting input coefficients divided by binom(13,k). Subdivide at midpoints by averaging adjacent coefficients until the coefficients are nonnegative on every subinterval. The check uses exact rationals.

We have C(0)=0, C′(0)=p/2 and

    C″(v)=m²/(2D²)+r(1−r)/(4D⁴)−mr/D³.

The right side decreases in r≥p at each fixed D≥1, since 1−2p<4m. Substitute p. The derivative in D then has the sign of −m²D²+3mpD−p(1−p), negative since 13p<4. At D=1 the bound is q/4+(m−p)²/2. Integration gives the constants claimed.

## Gradient discount

Restore γ and write C* for the first three terms in the displayed claim. The result so far is F(y)≤C*+βy²/2 for every y, at the same v. Convexity also gives F(y)≥F(b)+h(y−b). Take y=h/β. This proves the negative square exactly.

In the heat formula replace p(1−3p)t²‖H‖_F²/2 by [q/2+(m−p)²]t²‖H‖_F² and use the new β. The trace term is unchanged. Run the check function of smooth4.py at m=.2391 and 2000 steps per unit, as in shape4.py.
