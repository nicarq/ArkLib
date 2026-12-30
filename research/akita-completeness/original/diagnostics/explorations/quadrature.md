# Sharp degree needed for even one costly sign

This combines the [linear score](04.md), [Walsh projection](05.md) and [pairwise sign](22.md) questions. Put \(C=J1_{V^c}\) on the fresh prior of [(75)](../sign_carry.md), with the actual minimum ordered count and all gates. Consider any pointwise polynomial majorant of C on the fresh sign cube. It can depend on everything revealed before those signs. Its mean cannot be arbitrarily small, regardless of how it is found.

## Exact threshold

Given a single point of cost H and zero elsewhere, the table gives the **least multilinear degree** whose majorant has uniform mean strictly below the stated limit. Run `python3 -B diagnostics/sign_quadrature.py`. The [checker](../sign_quadrature.py) tests both adjacent degrees with integers and rational numbers and compares all degrees at dimensions 3 through 10 with exhaustive root enumeration.

| Free bits | H = 1, limit 4061/2¹⁵⁰ | H = 261632, limit 4061/2¹⁵⁰ | H = 261632, limit 1/2¹⁵⁰ |
|---|---:|---:|---:|
| 930 | 42 | 48 | 53 |
| 850 | 42 | 50 | 54 |
| 418 | 54 | 63 | 70 |

The first row applies before any sign observation. The other rows apply to polynomials **in free bits** after observing 80 or 512 independent parity forms. In general use n = 930 − rank. Choose any basis of the kernel and a representative per attainable label. Conditional on the label the coordinates are independent and fair. A polynomial in the original signs can have a different degree after substitution. This is a diagnostic of the per-fiber method. The actual objective averages over leaves and labels.

## Matching lower and upper bounds

Write j for Hamming distance from a fixed sign assignment. For each certified (n,d), the checker finds d distinct roots in 1,…,n consisting of adjacent pairs, plus n for odd degree. Let

    q(j) = ∏ over roots r of (1 − j/r).

This is nonnegative at integers and q(0) = 1. Substitution of distance gives a degree at most d point majorant, using Hq for cost H. There is a nonnegative weight wⱼ on zero and those roots such that

    ∑ⱼ wⱼ binom(j,t) = binom(n,t) / 2ᵗ    for 0 ≤ t ≤ d.

To compute candidates, the checker brackets polynomial zeros on the integer grid, then adjusts pairs with negative interpolation weights. The recurrence uses the degree-k coefficient of (1−z)ˣ(1+z)ᵐ⁻ˣ, obtained by logarithmic differentiation. This is only a search heuristic. The checker directly verifies every moment, every sign constraint and the equality E q = w₀ under the binomial law. No convergence claim or floating-point estimate is used.

Draw j from these weights and flip a uniformly random j-subset of the original assignment. Every monomial in t distinct flip bits has expectation 2⁻ᵗ by the displayed equations. Thus every polynomial of degree at most d in the signs has its original mean, including arbitrary nonsymmetric polynomials. Under this alternative evaluation a majorant has mean at least H w₀ from the center alone. This matches the upper bound and proves optimality. Monotonicity of the optimum with d justifies checking adjacent degrees. These auxiliary weights only test expectation identities.

## Consequence for the unrestricted estimate

The same lower bound holds for **every** nonnegative charge at its maximum, even if many points cost money. Writing α(n,d) for the certified w₀, any such method proving (75) must first meet

    E[α(n,d) max over free bits of C] < 4061 / 2¹⁵⁰.

Here the expectation is over the original earlier history, supports and any observed parity label. This isolates the loss inherent in restricting the majorant, even with exact moments. It does not apply to a method which controls a nonpolynomial remainder separately. It does not assume that every leaf has a positive charge. No contribution is removed from (75) by this diagnostic.

[The Lean lemma](../SignCarryScope.lean.in) `sign_moment_floor` checks the finite lower bound given a majorizing expansion and nonnegative weights matching its basis moments. The sign construction and numerical certificates above are separate from the Lean proof. No experimental frequency of high charges enters the argument.
