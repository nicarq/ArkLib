# An inner-mask test on both L4 tiers

Work with the fixed physical source and original inner law of [shellfour.md](shellfour.md), including its notation E,Y,σ,D and the projection A of [shelltilt.md](shelltilt.md). For every such source,

    Eᵢ Y⁴ ≤ 11.01 σ⁴.

For E≤28,000,000 the following implications hold. Each line uses just its displayed one-attempt hypothesis.

| Hypothesis | D/σ strictly exceeds if σ>0 | Eᵢ(−Y−D)₊/D at most | μ |
|---|---:|---:|---:|
| p₄<1/200 | .2525 | .1027 | .454 |
| p₄<1/40 | .115 | .85 | .176 |

In both lines D>0 and

    E > 25,033,103 + μ A / (64 (1−μ/256)).

In particular the shifted test in [coherent.md](coherent.md) holds at either displayed μ. Put d=μ/64 and e=25,033,103. The difference between its two sides is

    (1−d/4)(E−e) − d (|Th|²−Z/4).

When A>0 the strengthened coefficient pays the factor 1−d/4 since A≥|Th|²−Z/4. When A≤0, use D>0 and 31e≤776026197. This also gives the shifted test for any smaller nonnegative μ. The weaker threshold μ alone in the coefficient check would leave the factor 1−d/4 unpaid.

These pointwise implications do not estimate any exterior probability. Run [shellcross.py](shellcross.py) after [shellfour.py](shellfour.py). The numerical argument uses the same integer moments and Bernstein tests.

## A diagonal row at an edge endpoint

For one row write y for the 64-vector of normalized squared mask evaluations, with coordinate y₁ at the first odd root. For every real h of sum zero, at w=3.5,

    Eᵢ[(y₁−w)(h·y)²] ≤ 0.

Write h·y=a(y₁−1)+u·y with u of sum zero and u₁=0. We bound the three entries in this quadratic form.

* The coefficient on a² is Eᵢ[y₁³−(w+2)y₁²]+1+w. Average over odd substitutions first. This replaces y₁³,y₁² by D₁₂,D₁₁ of shelltilt.md. The unrestricted mean plus .637 times the unrestricted standard deviation is below −.0795. This is an upper bound on the inner mean since .637²≥1/θ−1.
* The coefficient paired with 2a is the dot product of u with the conditional mean of the vector having coordinates Dᵣ₂−(1+w)Dᵣ₁. Indeed the w times constant term pairs to zero. Project by O of shelltilt.md. The unrestricted projected mean has norm less than .000001, and the projected covariance has operator norm at most .29² by distant() with coefficient vector (−1−w,1,0). Applying the preceding standard deviation argument in every unit direction gives an absolute bound .185‖u‖.
* For the remaining term put v=(31·30/(128·127))/(31/128)². The unrestricted second moment of u·y is v‖u‖². Its unrestricted expectation after multiplying the square by y₁ is at most that same number. Indeed polarize the diagonal third moment formula of [uniform.md](../uniform/uniform.md) on the zero-sum subspace. The mixed moment E₀[(y₁−1)(u·y)²] is a positive constant times Σᵣ(1_{r=1}−1/64)uᵣ². Here the three real negacyclic matrices are simultaneously diagonal in paired frequencies. Passing to the inner law use nonnegativity for the y₁ term and the uniform.md variance loss bound for the negative term. The coefficient on ‖u‖² is at most (1−.628w)v/θ≤−1.168.

The asserted sign follows by completing the square. The same inequality holds at each other coordinate by permutation. Since the conditional second moment Q of an edge at one endpoint is a convex combination of these coordinates, the mixed estimate of shellfour.md now uses 3.5 in place of 4.334.

## Fourth moment and two shortfall estimates

Continue the proof of shellfour.md. With ν=1.111 the triangle cost is absorbed as there since 6ν/(w−1)≤6−3ν. At every x in [0,1] the resulting fourth moment satisfies

    9+6(w+νx)s+(11−4x²)s² ≤ 11.01(1+s)².

The checker uses intervals of width .001, with the upper endpoint in the linear coefficient and the lower endpoint in the quadratic one. The single-row and diagonal-only bounds are unchanged.

Use the same one-sided fourth moment proof and expected shortfall polynomial as in shellfour.md, now with 11.01. In each line use its cutoff d₀ on D/σ from the first table and ε equal to the hypothesis threshold divided by .9927 plus .000265. The numerical parameters are

| Threshold | j in the one-sided bound | j in the polynomial | t | b |
|---|---:|---:|---:|---:|
| .005 | 3.29023 | 2.7661 | .0023783 | 5.0655 |
| .025 | 2.909 | 2.72 | .0192 | 8.352 |

For zero variance, passage gives D>0 and there is no shortfall. Finally use the weight of shelltilt.md for the first line. For the second take constant .175 and coefficients .65,.35,0 on the same three angular functions. The checker proves nonnegativity again on [0,88]. With u the shortfall ratio in the first table, the same boxes and moment enclosures now verify

    4g (1−μ/256) > μ ( M + u W + (z+10⁻²⁰)/d₀ ).

This gives the two implications by the same mixed expectation calculation.
