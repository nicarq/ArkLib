# Two refinements of the fixed-plane estimate

Use fewplane.md with the same hypotheses and one additional exterior check. The two sets of projector diagonal entries, at positions 126 and 127 modulo 128 respectively, must each sum to at least .015. Retain ‖Pᵀx‖²≤51, now with prospective failure probability below exp(−108) under these tests. The prices are again t(a−V₀)+M. Here are the two-row M values. Run PYTHONPATH=../l3 python3 -B fewangle.py for both tables, printed as m, λ and the six values. No assertion of the tests' joint frequency is used.

| λ | .077 | .086 | .092 | .098 | .102 | .105 |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 6.08 | 7.00 | 7.77 | 8.78 | 9.75 | 10.76 |
| 21 | 6.22 | 7.28 | 8.24 | 9.71 | 11.37 | 13.27 |
| 22 | 6.40 | 7.65 | 8.97 | 11.44 | 14.43 | 17.39 |
| 23 | 6.63 | 8.20 | 10.22 | 14.54 | 18.80 | 22.29 |
| 23.5 | 6.76 | 8.57 | 11.20 | 16.57 | 21.20 | 24.84 |
| 24 | 6.91 | 9.06 | 12.49 | 18.78 | 23.66 | 27.43 |
| 25 | 7.30 | 10.54 | 16.01 | 23.45 | 28.70 | 32.70 |
| 26 | 7.86 | 13.04 | 20.22 | 28.29 | 33.84 | 38.04 |

## Cardinality charge

At activity h in fewplane.md put b₀=1.3 for h≤.26 and .9 otherwise. In envelope4.md replace each cardinality correction γx² by γ(|x|−b₀)₊². Indeed for y=cosh x,

    (1+hy)²/[y(1+h)²] ≤ exp((|x|−b₀)₊²/10).

The ratio increases with h, and in y first decreases then increases. Up to |x|=2.8 it is at most one. Through 11 the script checks intervals of width .01 using the maximum of one and the right-endpoint ratio. Beyond 11 replace y by exp(|x|), obtaining a bound exp(|x|−2) by the endpoint check and the fact that after division by exp(|x|) this expression decreases. The right exponent has slope above one on that range. Thus the support variance lower bound and the arithmetic mean in envelope4.md give the improved correction.

It is convex with derivative Lipschitz constant 2γ, so the same heat gradient bounds hold. To apply heat.md directly, first smooth by a centered Gaussian of variance tending to zero. The Hessian remains between zero and 2γ and the function and gradient converge pointwise. The quadratic growth bounds in heat.md with the same strict norm margin justify dominated convergence. In the undifferentiated term use (|x|−b₀)₊²≤x⁴/(16b₀²), by x²≥4b₀(|x|−b₀). Thus remove γ from the quadratic coefficient in R of fewplane.md and add γ/(16b₀²) to the quartic one.

## Angular average

For activity h put p=h/(1+h) and p′=h′/(1+h′) with h′=126h/[123(1+h)³]. At the pinned coordinate the polynomial estimate applies with p′ since 15p′−30p′²≥1. Relative to the common p bound at length √b and unit direction y, write z=P y. The resulting subtraction is at least .45(p−p′) b zᵢ². In fact with X Gaussian of mean √b zᵢ and variance at most 2td we have E X⁴≤(c·1140+12td) E X². The checker verifies (3(p+p′)−1)₊(c·1140+12td)/24≤.05. The absent coordinate directly saves at least p b zᵢ²/2. Leave the gradient estimate unchanged.

The total subtraction is a positive semidefinite quadratic form in y of trace at least 2x, where

    x=.015 b [p/2+.45(p−p′)]/2.

On averaging over the unit circle, the exponential of the negative quadratic is at most exp(−x)I₀(x), with I₀(x)=∑_{k≥0}(x/2)^(2k)/(k!)². At fixed trace the angular average is convex in the eigenvalues and maximal at rank one. Reduce the trace to its lower bound and use the circle integral of exp(x cos θ). The script sums through order 23 and uses one additional copy of the last term for the tail, valid for x<5. Within each integration interval the log of this average is convex in b by Hölder. Thus the same trapezoid argument works including this factor, and the clipped radial tail uses the factor at b=1140.

Finally at t=0 and b=1140 this same angular integral before applying the upper bound is E I₀(√b ‖Pᵀx‖). By positivity of the series this controls the event ‖Pᵀx‖²>51 with denominator I₀(u), u=√(1140·51). A lower bound is 5 exp(u)/(6π√u) by integrating on angles from zero through 1/√u and using exp(u(cos θ−1))≥1−uθ²/2. The checker verifies the claimed failure price.
