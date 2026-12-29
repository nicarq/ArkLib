# Fourth moment and shortfall at the L4 inner event

For the original inner law of [uniform.md](../uniform/uniform.md), let Y be the centered quadratic of an arbitrary fixed physical source and σ² its variance. Then

    Eᵢ Y⁴ ≤ 12.25 σ⁴.

With the L4 notation of [shelltilt.md](shelltilt.md), if p₄<1/200 and E≤28,000,000 then D=31E−776026197 satisfies

    D > .235 σ,     Eᵢ (−Y−D)₊ ≤ .115 D.

These are tests on the law at a fixed source. No additional restriction on the source, masks, query or early input is used. Run shellfour.py after shelltilt.py and the uniform checks.

## One row

Use the notation of shelltilt.md for the 64 squared evaluations yᵣ, the unrestricted expectation E₀, inner event I, θ=P₀(I)≥.7115 and conditional expectation Eᵢ. Put p=31/128, a=p·30/127 and v=a/p². On the zero-sum subspace the covariance of y under E₀ is v times identity. This follows by the diagonal second moment in uniform.md, using the symmetric negacyclic matrix whose Fourier eigenvalues are the coefficients of the linear combination, repeated on conjugate pairs. Thus any diagonal-row term normalized to unit unrestricted variance is

    U = h·y/√v,     Σ hᵣ=0,     ‖h‖=1.

Reindex by an odd substitution so that |h₁| is maximal. Write e for the first coordinate projected orthogonally off constants and normalized to unit length. Put s=⟨h,e⟩², u=63s/64=h₁². Then Σ hᵣ⁴≤min(u,u²+(1−u)²). In the raw fourth moment formula of uniform.md the trace of the fourth matrix power divided by the squared Frobenius square is Σ hᵣ⁴/2 by conjugate pairing. Keep that ratio in the computation, using the same bounds on the repeated-edge terms. This gives

    E₀ U⁴ ≤ A+B min(u,u²+(1−u)²),    A≤2.85,    B=6a₄/a²≤5.408,

where a₄=(31)₄/(128)₄ in falling factorials and A is M−B in the diagonal calculation there.

Let q have the 25 coefficients poly in the checker in ascending order divided by 10³⁵. The useful feature is that q is nonpositive throughout [0,5.452] yet correlated with U² on the unrestricted law. Write M=E₀[q(y₁) y yᵀ]/v, and let O project off e and constants. The checks give

    E₀ q(y₁)² < 2.388,     eᵀ M e ≥ 2.486,
    ‖O M e‖ ≤ .0002,       ‖O M O‖ ≤ .042.

For the sign use the Bernstein check of shellfit.py. For the moments use the coefficient extraction of shelltilt.md with three labels 1,i,j. With k copies of the first conjugate pair and one each of the others, a nontrivial resonance has signed multiplicities g,b,c where b,c are in {−1,0,1} and g is the signed representative of −bi−cj modulo 256 with |g|≤k. Store one of each pair of opposite tests. The same recursion works on y₁ alone through degree 48 with only the zero test. Powers above 31 in the support variable z/(1+z) never contribute, hence the truncation. The matrix norm bound uses maximum absolute row sum on the remaining 63 coordinates after subtracting row and column means.

In particular hᵀ M h≥2.486s−.042(1−s)−.0002. Thus R=U²−s q(y₁) satisfies E₀ R²≤5.51 by expanding and taking the bounds above on intervals of width .0001 in s. On I we have R≥U². On the complement, use the per-frequency upper bound P₀(y₁>5.452)≤.2885/64 from the polynomial majorant in uniform.md. Cauchy gives E₀ q(y₁)₊≤.104. Thus with β=E₀[1_{Iᶜ} U²]≤.372 from the same note,

    E₀[1_{Iᶜ} R] ≥ β−.104,
    Eᵢ U⁴/(Eᵢ U²)² ≤ ((√5.51−(β−.104)₊)/(1−β))² < 11.

Indeed for θ<1 subtract (β−.104)₊²/(1−θ) from 5.51 and multiply by θ/(1−β)². The same completion of the square as in uniform.md gives the displayed bound, increasing on the stated β range. At θ=1 the inequality follows directly.

## Several rows

Use the cross-term normalization X+D' of uniform.md when W>0, writing D'=Σ Dᵢ for the diagonal part to avoid confusion with the threshold D. Keep the quantities Cᵢⱼ, Zᵢⱼ, eᵢⱼ, dᵢ, sᵢ=Eᵢ Dᵢ², s=Σ sᵢ from there. Expectations now use the product of the inner laws. Put

    m=Σ sᵢ²/s²,     T=Σᵢ (dᵢ²−Σⱼ eᵢⱼ²),     L=Σᵢ dᵢ sᵢ.

Take m=1 if s=0. The one-row result gives E(D')⁴≤(3+8m)s² by independence. This also handles the unnormalized diagonal-only case.

For every frequency Varᵢ yᵣ≤ν=1.111, since the unrestricted variance is (63/64)v and the empirical second moment changes by less than .15 as proved in shelltilt.md. For an edge let Q be the conditional second moment of Zᵢⱼ given row i. It is a convex combination of the yᵣ with weights given by squared eigenvalue magnitudes of Cᵢⱼ, repeated over conjugate pairs and normalized by its unit Frobenius norm. Thus E Q=1 and Var Q≤ν. In the one-edge fourth moment bound J from uniform.md use ν in place of its old v. This gives J≤9. Meeting pairs of doubled edges cost at most 1+ν, while the disjoint-pair and cycle bound is unchanged. Since T is twice the sum of products of distinct adjacent edge weights over unordered pairs,

    E X⁴ ≤ 9−(6−3ν) T.

For the endpoint contribution E Dᵢ² Q use w sᵢ with w=4.334 by Cauchy, since Var Dᵢ²≤10sᵢ². The matrix Rᵢ=E[Dᵢ cᵢ cᵢᵀ]/p has eigenvalues E[Dᵢ yᵣ] by shift symmetry, hence norm at most √(ν sᵢ). In a doubled edge this gives |E DᵢDⱼ Zᵢⱼ²|≤ν√(sᵢsⱼ) by the unit Frobenius norm of Cᵢⱼ. Consequently

    E X²(D')² ≤ s+(w−1)L+ν s x,     x=min(1,√(2(1−m))).

Indeed 2Σ_{i<j} eᵢⱼ√(sᵢsⱼ)≤s both by arithmetic mean and ≤s√(2(1−m)) by Cauchy with Σ eᵢⱼ²≤1 over unordered edges.

Only triangles contribute to E X³D'. For an endpoint i the trace of Rᵢ with three oriented edge matrices has absolute value ≤√(ν sᵢ/2) by two Frobenius norms and the 1/√2 operator norm of the third. Sum the square roots of the edge weight products over triangles meeting i. Cauchy bounds this by

    √((dᵢ²−Σⱼ eᵢⱼ²)(1−dᵢ)/2).

Counting six orders and summing with Cauchy gives 4|E X³D'|≤12√(ν T(s−L)). Absorb this into 6(w−1)(s−L)+6ν T/(w−1). The T coefficient is covered by the saving in E X⁴. Hence

    E(X+D')⁴ ≤ 9+6(w+ν x)s+(11−4x²)s² ≤ 12.25(1+s)².

The last bound follows by completing the square, checked on intervals of width .001 in x. This proves the fourth moment assertion.

## Expected shortfall

Write ε=.005/.9927+.000265. On the specified event the comparison in shelltilt.md gives Prᵢ(Y≤−D)<ε. If σ=0 the assertion follows immediately. Otherwise apply the optional extension of uniform.md at j=3.44 with fourth moment constant 12.25 to get d=D/σ>.235. For Z=Y/σ put

    j=2.92,    t=.00225,    b=5.39,
    P(Z)=(Z+d)(Z−j)²(Z+2j−d).

For .235≤d≤j the pointwise bound is

    (−Z−d)₊ ≤ t P(Z)+b 1_{Z≤−d}.

Indeed P is nonnegative for Z≥−d. At −Z=x≥d it suffices to bound (x−d)(1+t(x+j)²(2j−d−x)) by b. When positive this can only increase on reducing d to .235. The checker verifies the bound on [0,20] by Bernstein coefficients, and the second factor is negative beyond 20. Taking expectations cancels the cubic. This gives

    E(−Z−d)₊ ≤ b ε+t(12.25−3j²+(1+j²)d(2j−d)) ≤ .115 d

by maximizing the difference of the last two sides as a quadratic. For larger d use monotonicity of the left side from d=j. Multiplying by σ proves the claim.

## Stronger coefficient for the first Fourier pair

In the notation of shelltilt.md, on the same rarer tier with E≤28,000,000,

    E > 25,033,103 + (.438/64) A.

Indeed for the same weight f the shortfall bound gives Eᵢ[fY]≥−D(M+.115W). Use σ<D/.235 in the discrepancy term of the upper bound on this mixed moment. The checker repeats the coefficient test with

    4g ≥ .438 ( M+.115 W+(z+10⁻²⁰)/.235 ).

All other weight and moment enclosures are unchanged. This only establishes the pointwise test. The later comparisons of shifted energies need separate numerical bounds at the larger coefficient.
