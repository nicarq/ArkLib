# Keeping the logarithm for large local tilts

This gives smaller coefficients b,m,n for exactly the conditional bound of localtilt.md at the mask grades of dirprice.md. It adds no independence or mask assumptions. The earlier comparison, subsequent averaging and exclusions are unchanged. The checker dirclip.py prints x, η, then (b,m,n) at R=.96 and R=1.72 respectively. For example at x=7 the two triples are (5.555,.02611,.01992) and (5.580,.02647,.08522). At x=100 they are (22.052,.19350,.91744) and (22.052,.19350,6.75157).

Use q=3/θ. In the column proof of tiltsquare.md, before replacing the logarithm by the argument minus one, let P be the nonnegative-coefficient multi-affine polynomial in the six local δ's bounding the expectation at one column. Include the product remainder of that note. Increase its constant to p=1+qa₀/512 using the rounded coefficient of price(). On the diagonal of equal arguments t the positive-degree coefficients of P are bounded by q aᵢ/512.

In each column move along δᵢ(t)=min(δᵢ,t) starting at zero. For t<δᵢ let dᵢ be the i-th partial derivative of P at the vector with all arguments t. Then

    ∂ᵢ log P(δ(t)) ≤ dᵢ/(p+t dᵢ).

Indeed the actual partial derivative d is at most dᵢ, and P(δ(t))≥p+t d by multi-affinity and nonnegative coefficients. The fraction is increasing and concave in the derivative. Each position k is active up to its own δₖ in all three columns where it occurs. Those occurrences account for one slot in each role. Thus the three dᵢ sum to half the diagonal derivative by pair symmetry, regardless of all other active slots. Apply Jensen to the three fractions for this k, and sum over k. Writing

    h(t)=∑_{i=2}^6 i aᵢ t^(i−2),    u(t)=(q/3072)(a₁+t h(t)),

the total cost from the 512 logarithms divided by q is at most

    a₀ + (1/1024) ∑ₖ ∫₀^{δₖ} (a₁+t h(t))/(p+t u(t)) dt.

Here 512 log(p)/q≤a₀ covers the starting value. Use L=a₁/p. For any [x,y] in the mesh of step 1/128 the integrand is at most L+2wt where

    w ≥ max(0,(h(y)−L u(x))/(2(p+x u(x)))).

This follows by subtracting L first and using monotonicity of h,u. Take the maximum over intervals through √D(R), rounded up. This bounds the integrated cost by a₀+Lδ+wδ² at each position. The mesh need cover only this interval because all three arguments in D are bounded by R.

Continue as in localtilt.md with two changes. First use H₃=(η H₂ + H₄/η)/2 for the indicated positive η by Cauchy and Young. Second use

    F(x)=θ·1024 Z(x)+a₀+L ξ/2+D(x)[L/(2ξ)+w].

All coefficients are still nonnegative, so the same reduction to one variable and the same tangent extension apply. The script checks all arithmetic with rational upper bounds and the indicated radii. No truncation of the underlying tilts or response law occurs.
