# Paying only the positive excess in the L4 spectral integral

Use the Full comparison, earlier subprobability and S of cash4.md. This substitutes a less demanding hypothesis on that same experiment. It does not establish the new hypothesis for all requests. It needs no T₁ rank for the ordinary Full version. There is no moment of a power of the residual and no assumption on the shape or support of X₂.

At any reached X₂ take a single prospective L2 mask tuple. Expose all supports, then the 930 signs σⱼ in a fixed order. Use arbitrary finite real dⱼ predictable from X₂, supports and earlier signs. These choices can also use auxiliary independent data. In particular the fresh binary grid in cash4.md may be sampled first, but actual later setup readings and observed success of the L2 trial may not be used. Put

    M = ∏ⱼ exp(3 σⱼdⱼ)/cosh(3dⱼ).

A convex combination of these M with support-dependent weights chosen before signs is allowed too. Evaluate the chosen function on the actual selected L2 masks. Define

    W = min(exp(104), exp(S+3(μ−23.2)₊)),
    R = (W−1−exp(a)M)₊.

Take one row of the table. The remaining hypothesis is E[1_eligible R]≤d, on the earlier subprobability of cash4.md. Use only earlier eligibility indicators permitted there. In particular the ordinary opening cutoff is applied in the conclusion, not in this expectation.

    ordinary U+C₃ cutoff    a      d
       730000               4      7
       730000               4.1    1
       720000               5     36
       705000               6    539
       705000               6.5  275

The alternative Full version with its earlier donor uses any 705000 row, with C₃≤0 and the earlier comparison as in cash4.md. The resulting E₄≥25033103 joint price is below exp(−92), apart from the same external exceptions. Indeed on the fresh proposal conditional on the supports every successive factor has conditional expectation one. Thus E M=1 there and the reached selected law has E M≤1.01 by ../../carry/argument.md. Dropping eligibility for this positive term and applying the main bound in cash4.md yields

    exp(−99+.000108·(cutoff−705000)) (1+1.01 exp(a)+d) + exp(−94).

Run python3 -B predict4.py beside the terminal modules to check the table. The elementary inequality W≤1+exp(a)M+R leaves an excess only on the event where both terms together fail to pay the conditional price. There is no need to bound the probability of that event if its weighted excess is directly controlled.

## Two explicit choices

For the simplest choice let dⱼ be the coefficient of the j-th sign in the raw ℓ of cash4.md evaluated on the current support. This pays the actual sign normalizer instead of a uniform subgaussian constant. The second choice, described next, aims to include both low and middle fluctuations cheaply. It uses the vector g in linear4.md, with no rank assumptions. Here χ is defined on the unrestricted integer L2 response by extending the high quotient. The algorithm only approximates a conditional mean. Its normalization identity is exact for any predictable dⱼ.

Order sites lexicographically by row and mask position. Let a denote the raw response vector contributed by the current sign when positive. Write u for the contribution of all earlier signs, j for the number of signs still to come after the current sign, and d⁰ for the raw coefficient. All of a,u and j are known before the current sign. Use the following d:

* For j≥256 take d⁰.
* For 4≤j<256 take d⁰ plus

      Σₖᵢ gᵢ (15/π) exp(−j/100) cos(π(uₖᵢ+8.5)/128) sin(πaₖᵢ/128).

* For j<4 take half the difference between the averages of χ at the two possible signs, each over all 2^j remaining sign assignments.

The middle expression uses the first sine harmonic of the centered sawtooth with an approximate attenuation. It is a definition of a predictor, without relying on the accuracy of that approximation. For the last step the low-plus-middle correction to the raw term is exactly (15/16)(l+1/2)−15e, with e as in linear4.md. One can evaluate the signs backwards on an already given tuple by subtracting the exact current and later raw contributions. The remainder is identically u and does not reveal future signs.

See [the joint numerical check](cashreplay.md) for the final statistic and its limitations.
