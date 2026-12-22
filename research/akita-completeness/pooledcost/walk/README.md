# Raw comparisons for the original expected response

For the [original expected response](../law.md), the nonnegative event below is exact at infinite horizon. No small probability has been proved for this event. The same law has two additional signed integral representations.

The first result represents the actual charge by a nonnegative survival event with a random threshold. Its finite versions can stop early. The second uses 1,377 whole conditional proposals at most. The third gives an exact signed integral at 21 proposals on average, with unbounded worst-case work. A finite signed version uses fewer than 22.000006 on average, at most 4,194,304, and has error at most 60,352 billionths. The last section gives lower bounds on fixed-size distribution-free methods. All are mathematical integration results, independent of the protocol's own proposal budget.

The [shared replay](../../leanpool/experiment.py) regenerates the tariff and runs all eight arithmetic checks in a temporary directory. The [pool](../pool/INDEX.tsv) records the Lean modules. The comparison laws at the end are separate from the honest sampler.

## Direct nonnegative event for the actual response

Fix any admitted request and ordinary query in the original ideal shared setup experiment, with all first-success rules as in historymass/README.md. The formulas below keep the 73,231-byte plan. Write I for the original reached expectation of D. Freeze the entire reached L2 prefix. Use the constants of pooledcost/Statement.lean, with β=37/25000 before transfer, and put

    C=(S−αV)_+,   b=βV,   r=γ m(xD)/g,   H=99/8.

Here m is the original multiplier, including the zero branch and the branch equal to five. In particular xD uses the prescribed centered prices. Use independent copies Pᵢ of the whole original conditional raw proposal at this same prefix. Every copy has freshly drawn masks and opening point with their full internal reuse and dependencies. It includes the original cutoff, caps, column bill and stop convention. A stopped copy contributes Pᵢ=0. These copies and the random threshold below index integrals only. They are unrelated to how many retries the prover actually runs.

Draw U uniformly on [0,H), independently. For any horizon n≥1 let Eₙ be the event

    R₂ holds and for EVERY j from 1 through n,   ∑ᵢ₌₁ʲ r(Pᵢ−b) > U.

The same U is used for every j. Let E∞ be the decreasing intersection. This is an exact representation and a finite comparison

    I = H Pr_reached(E∞),
    I ≤ H Pr_reached(Eₙ) ≤ I + wₙ,
    I ≤ 1.003291 H Pr_raw(Eₙ).

In Pr_raw use one proposal at each earlier level, retaining mandatory stops and the same shared setup. The transfer uses residualrank/response.md § Integrating the test on the nonnegative conditional event probability. The statistic uses selected values and fresh ideal draws, with no dependence on the earlier rejected attempts or indices. This requires the original ideal-label and early first-success assumptions. The last inequality holds also at infinity by continuity from above.

Using [the sharper first-passing estimate](../guards.md), replace 1.003291 by 1.000421. For the response alone **Pr_raw(Eₙ) ≤ 8,102/10⁹ suffices** if both image terms vanish. The previous factor gave 8,079/10⁹. [survival.py](survival.py) checks both inequalities. The unrestricted event probability remains open.

### Why a single event works

Let Zᵢ=r(Pᵢ−b). Its upper bound is r(C−b)_+≤H from V≥7726610880, the actual cap and m(xD)≤5. For any finite sequence let s₀=0 and sᵢ its partial sums. Extend by sᵢ₊ₙ=sᵢ+sₙ. Write Lᵢ=min_{0≤j<n} sᵢ₊ⱼ. If sₙ≥0, adjoining the last term sᵢ₊ₙ to the ith window cannot decrease its minimum, so Lᵢ=min(sᵢ,Lᵢ₊₁). Therefore

    ( min_{1≤j≤n}(sᵢ₊ⱼ−sᵢ) )_+ = Lᵢ₊₁−Lᵢ.

Sum over rotations 0≤i<n to obtain sₙ. If sₙ<0 every left side vanishes by taking j=n. Thus the sum over rotations always equals (sₙ)_+. For independent identical conditional draws the rotations have equal law. This is rotation of the list of whole proposals only. It uses no symmetry within a mask, support or opening. The first minimum is at most H, so integrating U and averaging the rotations gives

    H Pr(Eₙ | prefix) = E[(Z₁+⋯+Zₙ)_+]/n.

That quantity majorizes D=(E Z₁)_+ by convexity and converges to it by the variance bound below. Taking decreasing limits yields the exact identity. The finite event can stop on the first sum at or below U. This early exit concerns the integral. In particular, a stopped proposal need not force exit if the sum stays above U after subtracting the credit.

### Width of the nonnegative event

The original comparison in pooledcost/averages.md gives wₙ=W/√n, W≤.154866522, for every n. For n≥1,500,000 one can take **wₙ=.123600711/√n**. Use zero error at C≤b or b=0. Otherwise let p=b/C, t=p(1−p), R=rC. As in that prior proof, affine contraction moves the mean of X=P/C to p on the appropriate hinge branch. Replacing each X independently by a conditional Bernoulli of mean X increases the hinge expectation by convexity. For the resulting Bₙ of law Bin(n,p), put h=⌊np⌋. Subtracting p Pr(Bₙ>h) from p Pr(Bₙ₋₁≥h) gives the largest error at fixed p, R,

    R t Pr(Bₙ₋₁=h) ≤ R√t/(2√n).

The last bound is half the standard deviation. Maximizing R√t gives 2W=(5γS/(2g))√(β/(α+β)).

For a sharper bound put s=5γS/g and t₀=1/1700. If t≤t₀ use R≤sβ/(β+αp)≤sβ/(β+αt). The function √t/(β+αt) increases up to β/α. Thus √n times the error is at most sβ√t₀/[2(β+αt₀)]. Otherwise M=(n−1)t is at least M₀=(n₀−1)t₀ for any specified n₀≤n. The binomial coefficient integral, obtained by expanding the characteristic polynomial and integrating the integer frequencies, gives

    Pr(Bₙ₋₁=h) ≤ (2/π)∫₀^{π/2} exp(−2M sin² x) dx
                  ≤ (1+1/(4M))/√(2πM) + exp(−M/2).

Indeed the modulus before the exponential bound is (1−4t sin²x)^((n−1)/2). Split at sin x=1/2. On the lower part use u=sin x and 1/√(1−u²)≤1+u². Extend the resulting two Gaussian integrals to infinity. On the upper part use exp(−M/2). Since √M exp(−M/2) decreases above one, √n times the error is bounded by

    2W √(n₀/(n₀−1)) [(1+1/(4M₀))/√(2π) + √M₀ 2^(−⌊M₀/2⌋)].

The larger of these two bounds at n₀=1,500,000 is below .123600711. Thus the sufficient fixed horizon for width alone drops to 1,518,316. The script uses the unrounded coefficient. Each use of this width applies also to the finite randomized integration formula below, which has exactly the same conditional mean.

### Work and precision

The count of whole proposals is at most n. Its chance of exceeding j for 1≤j<n is exactly Pr_reached(Eⱼ). Thus the expected count is bounded by

    1 + (n−1) I/H + (1/H) ∑_{j=1}^{n−1} wⱼ.

This work bound needs no assumption that I is small. For the illustrative final column only, suppose I≤100309/10⁹. The same conditional estimates apply to the raw version using its own expectation. The displayed widths have no small-I hypothesis.

| Horizon | Width in billionths, rounded up | Expected count below if I meets that budget |
|---:|---:|---:|
| 1,518,316 | 100,309 | 39.542 |
| 2,097,152 | 85,351 | 48.548 |
| 4,194,304 | 60,352 | 77.530 |
| 16,777,216 | 30,176 | 220.434 |

For the sum of widths use the preceding bounds on intervals starting at 1, 100000, 500000, 1000000 and 1500000. On [l,h) use ∑ 1/√j ≤ 1/√l + 2(√h−√l). The work table describes analytical cost. It is neither a probability estimate nor a bound on the number of protocol retries. A finite draw returning H on success and 0 otherwise has second moment exactly H times its mean. No signed cancellation is required.

### Checks

Run python3 -B survival.py and python3 -B walk.py. The arithmetic replay uses the Machin interval from coefficients.py, upward square roots and exact rational comparisons. The walk replay explicitly sums every cyclic word through length seven over four values and the conditional endpoint comparison through length eight. For rational values the threshold can be sampled exactly. Since 5Pᵢ and 25000b are integers, choose L divisible by the denominator of H and by 25000 times the denominator of r. Each partial sum is a multiple of 1/L. An integer uniform in [0,LH) divided by L gives the same strict comparisons after integration. The function test_event(V,xD,draw,randbelow,n) uses that rule, given the fixed-prefix whole-draw callback and an independent uniform-integer callback. Outputs are in [survival.log](survival.log) and [walk.log](walk.log).

See [CycleScore](../pool/modules/CycleScore.lean) and [SurvivalPrice](../pool/modules/SurvivalPrice.lean). PooledCost.CycleScore.cyclic proves the window identity, average takes expectations under the stated equality of rotated means, upper_step and drift check the original cap and charge, response_walk checks the finite upper comparison and raw_target checks the 8079 arithmetic under the transfer hypothesis. These use the checked Pool.ProposalSeries and its imports. The actual sampler mapping, occurrence of the event, Fourier bound, limits and early selection remain written arguments.

## Fixed numbers of proposals for every admitted request

Use historymass/README.md § Experiment, pooledcost/law.md, pooledcost/Statement.lean and residualrank/response.md under the fixed experiment. The complete ideal shared setup belongs to the L2 prefix. Earlier selections keep their original masses, and the proposal is the original pooled P including the pass, cutoff, column images, opening and caps. Preserve all the original multiplier branches with the original centered xD, the original 73,231-byte schedule and actual retries. Write I for the reached expectation of D. For each k ≥ 1024, there is an explicit signed statistic on k unselected whole proposals at this same prefix. Its reached integral J_k satisfies

    I ≤ J_k ≤ I + W_k.

| k | Upper width in billionths | Prior pooledcost/averages.md width in billionths |
|---:|---:|---:|
| 1,377 | 100,264 | over 4,170,000 |
| 2,048 | 66,708 | 3,422,099 |
| 4,096 | 32,996 | 2,419,790 |
| 8,192 | 16,409 | 1,711,050 |
| 65,536 | 2,042 | 604,948 |

The first k at which this signed polynomial width alone is below 100,309 billionths is 1,377. The earlier sufficient width needed 2,383,611 copies. This does not say that J_k is below 100,309 billionths. There is no empirical estimate in this comparison. One must still bound the integral, including the two additional image terms for the full L3 diagnostic. Signed terms can be large. Use the comparison for exact or bounded integration. The width is a deterministic pointwise approximation error after averaging over the conditional product law. It gives no sampling error guarantee.

## Which raw variables to average

Let S, α, β, γ, g have the values of pooledcost/Statement.lean, with β=37/25000 before transfer. At a prefix set C=(S−αV)_+, b=βV, r=γ m(xD)/g and μ=E[P]. Then 0≤μ≤C. On b≥C return zero, including C=0. On b=0 one proposal priced at rP suffices. Otherwise set z=2b/C−1, φ=arccos(z), s=sin φ. For one raw P put X=2P/C−1.

Take k independent copies of the complete conditional raw law using fresh masks and a fresh opening point within each copy. The actual shared mask reuse across columns and common point inside a copy are unchanged. Each copy uses the very same prefix and setup. They index a finite integral only. There are no added protocol draws, attempts or proof fields. Define

    R₀ = 1,   R₁ = X₁,   Rⱼ = 2Xⱼ Rⱼ₋₁ − Rⱼ₋₂.

For the coefficients specified below the statistic is r∑ cⱼ Rⱼ. Given the prefix, the mean of Rⱼ is Tⱼ(2μ/C−1) where T is the Chebyshev polynomial of the first kind. This follows by induction since Xⱼ is independent of the earlier copies given the prefix. No transcript is conditioned on a successful L2 proposal. The estimated conditional mean is nonnegative even though individual integrands can have either sign. The first-success density comparison of residualrank/response.md therefore also gives I ≤ 1.003291 J_k^raw when J_k^raw uses one proposal per earlier level with stops at zero. Apply selection to the conditional mean, never to the individual signed summands. The width in the table is for J_k on the original reached masses.

## A one-sided approximation

Approximate F(x)=(C(1+x)/2−b)_+ on [−1,1]. Its Chebyshev coefficients, normalized so the constant term is included as written, are

    a₀ = C/(2π) (s−φz),
    a₁ = C/(2π) (φ−zs),
    aⱼ = C/π (z sin(jφ)/j − s cos(jφ))/(j²−1),   j≥2.

Indeed F(cos θ)=C(cos θ−z)_+/2 on [0,π]. Integrate each cosine on [0,φ] using the product-to-sum identity. The resulting series converges absolutely and uniformly since aⱼ=O(j⁻²). It coincides with the original function by uniqueness, which also follows by approximating the continuous difference by polynomials in cos θ and integrating the squared difference.

Define

    A = (2k+1)/(2k(k+1)),   L = .356/k,
    U = 1/(2k(k+1)),        R = 1/(k(k+2)).

The tail sums of 1/(j²−1) and 1/[j(j²−1)] for j>k telescope to A and U. Write G(t)=∑_{j>k} cos(jt)/(j²−1). Then −L ≤ G(t) ≤ A. The lower bound is proved below. By the geometric sum and summation by parts, |G(t)|≤R/|sin(t/2)| when the denominator is nonzero. In particular s |G(θ+φ)|≤2R for 0≤θ≤π, since both sin(φ/2) and cos(φ/2) are at least s/2. Thus the remainder after k has upper and lower bounds

    −C/π (U+R+s A/2) ≤ F(x) − ∑_{j=0}^k aⱼ Tⱼ(x) ≤ C/π (U+R+s L/2).

Here the main cosine tail is −Cs[G(θ−φ)+G(θ+φ)]/(2π), and the sine part costs at most CU/π. Keep all coefficients through k and add C/π (U+R+s L/2) to the constant. This produces an upper polynomial. One may round each adjusted coefficient to a rational within 1/[(k+1)k²] in price units and then add a further 1/k² to the constant. Since |Tⱼ|≤1 this still majorizes F, with extra width at most 2/k² in price units.

### The scalar tail bound

By symmetry and periodicity reduce t to [0,π]. For t≥6/k use |G(t)|≤R/sin(3/k)≤.356/k by sin u≥u−u³/6. Otherwise put x=kt. Compare kG(t) to B(x)=∫₁^∞ cos(xy)/y² dy. On [(j−1)/k,j/k] replacing cos(xy) by cos(jt) costs in total at most t using the Lipschitz constant one and integrated weight one. The total absolute weight discrepancy is

    k ∑_{j>k} (1/[j(j−1)]−1/[j²−1]) = 1/[2(k+1)].

Integration by parts gives B(x)=cos x−x(π/2−Si(x)), with Si(x)=∫₀ˣ sin u/u du. For the integral to infinity, insertion of exp(−h u) with h>0 gives arctan(1/h) by differentiation in the sine frequency, and the tails after M are bounded by 2/M uniformly in h by summation by parts. The continuous value at x=0 is one. Therefore on [0,6]

    B(x) ≥ 1−355x/226 + ∑_{j=1}^{10} (−1)^{j+1} x^{2j}/[(2j−1)(2j)!] ≥ −.349.

The omitted alternating tail starts positive and decreases in magnitude. The second inequality follows from exact degree-20 Bernstein coefficients on sixty intervals of width 1/10, all above −.349 as checked in degree.py. Consequently kG(t)≥−.349−6/k−1/[2(k+1)]≥−.356 for k≥1024.

### Width after the real multiplier and credit

Set d=α+β, B=2(U+R), D₁=(A+L)/2 and u=α/(2d). The conditional width is at most

    r [ (B C + D₁·2√(βV(S−dV)))/π + 2/k² ].

For nontrivial prefixes, 0≤V≤S/d. With w=1−2dV/S one has C=S(1−u+u w) and Cs=S√(β/d)√(1−w²). Apply Cauchy–Schwarz to (w,√(1−w²)), use the true multiplier bound r≤5γ/g, and upper-bound 1/π by 106/333. A uniform valid width is

    W_k=(5γ/g)[ (106S/333)( B(1−u)+√(D₁²β/d+u² B²) ) + 2/k² ].

The original reached mass is at most one, giving the displayed table after upward rounding. This is a bound on the original post-mean positive part and leaves the original D unchanged.

### Checks

Use Python 3 with assertions. Run python3 -B degree.py and python3 -B coefficients.py. The former checks the Bernstein bound, constants and widths by exact rational comparisons and integer square roots. The latter constructs rational coefficients with directed intervals and checks polynomial values at selected arguments. For the generator, Machin's identity bounds π with alternating arctangent sums. The half-angle formula for φ reduces the argument below 1/2. The sine and cosine recurrences use fixed point rounding at precision 1/T. A local perturbation is multiplied after j steps by a Chebyshev polynomial of the second kind of absolute value at most j+1, by the sine ratio or its endpoint limit. Hence j²/T encloses each computed sine and cosine at index j. The coefficient widths are checked before returning the rational list. The tests also expand exact signed products on artificial finite laws. They are arithmetic controls only.

See [ProposalSeries](../pool/modules/ProposalSeries.lean) and [SeriesWidth](../pool/modules/SeriesWidth.lean). The pool imports are Pool.ResponseCap and Pool.IndicatorAverage with their transitive dependencies. The first module proves the signed finite recurrence, the conditional comparison given a majorant and its error, and integration on the reached submeasure. The second checks the degree-1377 numerical width via a completed quadratic assuming the displayed tail bound, using a rational wave upper bound whose square exceeds 4βV(S−dV) by at most one. Such a rational approximation exists by density. The Fourier estimates, physical correspondence, projection and sampling arguments remain written steps.

## A second comparison with controlled moments and random work

This auxiliary integral gives **exactly the original reached expectation I with 21 whole proposals on average**. Its work has no fixed upper bound. A finite alternative gives the old upper comparison at 4,194,304 copies, now with error at most 60,352 billionths, using fewer than 22.000006 proposals on average with the same worst-case number. That finite alternative has a second moment at most **12.375 I + .447**. All claims concern the analytical statistic. It is signed. It neither modifies the protocol nor generates an empirical guarantee on I.

Use the original prefix, V, C, b, r and original P. Return zero on b≥C or r=0. Otherwise write

    p=b/C,   R=rC,   X=P/C,   θ=E X,   D=R(θ−p)_+.

All expectations until integration are conditional on this prefix and shared setup. Generate an integer J≥1 with probabilities qⱼ. Draw n=2ᴶ fresh whole proposals at that very prefix. Keep all column dependence, each proposal's single opening point and stopped proposals. Let u,v be the two means of X on the first and last halves, m=(u+v)/2. Calculate

    B = (R/n) ∑ᵢ (Xᵢ−p)_+,
    Aⱼ = R [((u−p)_+ + (v−p)_+)/2 − (m−p)_+],
    T = B − Aⱼ/qⱼ.

The signed adjustment matters. The mean of Aⱼ is Hⱼ₋₁−Hⱼ where Hⱼ=R E[(mean of 2ʲ copies of X − p)_+]. Also E[B | J=j]=H₀. Each Aⱼ≥0 by convexity. Thus T has mean H_L if levels 1 through L have positive mass and no others occur. For all positive masses over the infinite sequence, T is integrable since ∑E Aⱼ≤H₀. Its mean is D by the same telescoping identity and Hⱼ→D. This draws no fresh prefix, conditions on no additional pass and never takes a positive part of a signed score after the subtraction.

For completeness, Hⱼ−D≤R√(p(1−p))/(2√n). To see this move the mean to p using the affine contraction X↦X+(1−X)(p−θ)/(1−θ) if θ<p, and X↦pX/θ if θ>p. On the first branch the positive hinge increases. On the second the error equals the expectation of the negative hinge, which increases under the second contraction. At mean p the two hinge means equal half the expected absolute deviation. Cauchy–Schwarz and the variance bound for [0,1] variables now give the result. In particular the uniform bound is W/√n with W²=(5γS/g)²β/[16(α+β)], the same as in pooledcost/averages.md.

### Second moment of the correction

At every prefix

    E Aⱼ² ≤ cⱼ = min{a², W²/(2ʲ−1)},      a=(5γ/g) β S/[2(α+β)].

The first inequality follows from Aⱼ≤Rp/2 on a straddling pair and Aⱼ=0 otherwise. For the second, fix the list of n draws, then split into equal halves at random. This changes no unconditional distribution because the draws were independent at this prefix. Write d=Aⱼ/R. If u≤v and the two halves straddle p, then 2d=min(p−u,v−p). One has

    2d m ≤ p |u−m|,    2d (1−m) ≤ (1−p) |u−m|.

For m≥p the differences after taking the right side minus the left are u(m−p) and (1−u)(m−p). For m≤p the differences are v(p−m) and (1−v)(p−m). Swap the halves when needed. Multiply the two inequalities and take the split average. Conditional on the fixed list,

    E[(u−m)²] = ∑ᵢ(Xᵢ−m)²/[n(n−1)] ≤ m(1−m)/(n−1).

Indeed u−m=(1/n)∑ᵢ εᵢ(Xᵢ−m) for a uniformly balanced assignment of signs. Each off-diagonal sign product has expectation −1/(n−1), by squaring the zero sum and using exchangeability. If m∈{0,1} the correction is zero. Otherwise cancel m(1−m), giving E Aⱼ²≤R²p(1−p)/[4(n−1)]. Maximizing over V gives the claimed cⱼ.

### Second moment of the base

Put H=12.375. By the original floor V≥7726610880 and multiplier ≤5, R(1−p)≤H. If λ=E[1/n], then

    E B² ≤ H D + 4λ W² + 4(1−λ)a².

Indeed, let Y=R(X−p)_+. At a fixed level E B²=E[Y²]/n+(1−1/n)(E Y)². Write h=R(1−p). Since Y≤hX, E[Y²]≤h² θ≤HD+h²p and (E Y)²≤h² θ²≤HD+h²p². For the last comparison, θ>p gives (1−p)(θ+p)≤1. Apply h²p≤4W² and h²p²≤4a². This calculation retains the actual θ even when the charge is zero.

### Finite and infinite choices

For a finite L let qⱼ=2⁻ʲ/(1−2⁻ᴸ). Then E n=L/(1−2⁻ᴸ) and λ=(1+2⁻ᴸ)/3. Both terms in the difference defining T are nonnegative. Consequently

    E T² ≤ H D + 4λ W² + 4(1−λ)a² + ∑ⱼ cⱼ/qⱼ.

| L | Expected draws below | Maximum draws | Prior width in billionths, rounded up | Remainder above H D |
|---:|---:|---:|---:|---:|
| 22 | 22.000006 | 4,194,304 | 75,619 | .447 |
| 24 | 24.000002 | 16,777,216 | 37,810 | .495 |
| 28 | 28.000001 | 268,435,456 | 9,453 | .591 |
| 36 | 36.000001 | 68,719,476,736 | 591 | .783 |
| 55 | 55.000001 | 36,028,797,018,963,968 | 1 | 1.238 |

For the exact infinite choice use ρ=19/40 and qⱼ=(1−ρ)ρʲ⁻¹. Then E n=2(1−ρ)/(1−2ρ)=21 and λ=(1−ρ)/(2−ρ)=21/61. One obtains

    E |T|^(9/5) ≤ (H D + .034)^(9/10) + .986.

For the base use the second moment and concavity. For the adjustment use ∑ⱼ cⱼ^(9/10)/qⱼ^(4/5). From j=11 onward the ratio is at most ρ^(−4/5)·2^(−9/10)<.973 since cⱼ=W²/(2ʲ−1) there. Sum that geometric majorant. For nonnegative x,y, |x−y|^(9/5)≤x^(9/5)+y^(9/5). No second moment claim is made for this infinite choice.

The counts assume an active prefix. Skipping zero branches can only reduce work. Assign zero before reach. Integrating the finite second moment bound on the original reached submeasure gives the asserted bound with I in place of D. For the infinite choice the same substitution is valid by concavity after padding the reached mass to one. All bounds apply to the raw early path as well with its own expectation. Under the existing first-success comparison the exact integral satisfies I≤1.003291 E_raw T, and the same upper comparison holds for the finite score. Only the nonnegative conditional mean is subject to the selection inequality. No separate transfer of signed values is used. For this test alone, E_raw T≤99,979/10⁹ would suffice when both image costs are zero. A proof of this small integral on the actual law is still missing.

### Replay

Run python3 -B levels.py and python3 -B multilevel.py. The former checks constants with exact rationals, square roots rounded up and tenth roots enclosed by bisection. The latter provides score(V,xD,draw,randbelow,L), with rational V and xD, a fixed-prefix independent whole-draw callback returning the original rational P, an independent uniform integer generator on [0,n), and L=None for the unbounded version. Its checks sum laws of two and three atoms by rational convolution, including a law exactly at the credit threshold. They prove no sampling fact about honest histories. Logs are levels.log and multilevel.log.

See [SplitScore](../pool/modules/SplitScore.lean) and [LevelScore](../pool/modules/LevelScore.lean). PooledCost.SplitScore.pointwise and split_average prove the scalar inequalities and the conditional correction bound given the split variance. PooledCost.LevelScore.balance checks the base scalar inequalities. The adjust, second and telescope lemmas in that namespace handle signed averaging and the finite level identity. These build on Pool.ProposalSeries and Pool.IndicatorAverage. The sampling interpretation, exchangeability, variance calculation, infinite sum and integrated arithmetic remain written arguments.

## How much can a distribution-free comparison improve?

Here are two lower bounds for a precise restricted method. Use k independent whole raw draws at one fixed prefix. Require a single score, independent of their unknown probabilities, with expectation in [D,D+e] for every two-point law of P on {0,C}, at e=100309/10⁹. It may depend on the image prices, exact V and multiplier, outcome labels, their order, any independent extra randomness and the endpoints. The same lower bounds hold if the number of proposals used can vary but is always at most k, by padding. Integrate any extra randomness first.

* For nonnegative scores this requires k≥336,116.
* For signed scores it requires k≥702. The signed construction above suffices at k=1,377 even for the whole class of conditional laws and all allowed multiplier branches.

Both lower bounds concern comparison laws only. Their arrays pass separate digit, packing and tariff checks. No assertion is made that they occur as histories or that any mixture of their outcomes is the true raw law. A comparison using additional information about the honest proposal probabilities is outside the lower bounds. These are restrictions on distribution-free comparison techniques, without implying a lower bound on the actual honest response.

### A fixed price array

Use pooledcost/periodic/evaluator.py with its first assignment of whole, half and residual rows and the checked original prices.json. The first 512 of 2,400 image positions have energy 7,400, the rest have energy 3,908. All have two equal half energies. Each set comprises entire eight-plane groups. For each energy E, comparison.py constructs 64 radix-16 digits in {3,4,5,6,7} of weighted energy E/2, counting the first digit in each group of four once and the others twice. Duplicate these 64 digits for the second half and repeat across all eight planes, so every word has an ordinary valid radix-16 representative. The script checks the inverse split after packing with law/prefix.hpp. On one outcome set the pass bit and add 57,344 to each column from four packed planes of all −8 digits. Those can be obtained from the low and middle digits of −136, with high digits zero. On the other outcome set stop. This specifies numerical arrays only. The conditional success weight is a free p in [0,1].

The evaluator gives V=425702768800, xD=5651776980628403786421/6438276625450000000000, multiplier 5, enabled branch and pass bill 12455890394016≥S. Thus P is either 0 or C=256578338720. Put p₀=b/C=19688753057/8018073085000 and R=rC=160361461700000/25624340969291. The quantity to estimate is f(p)=R(p−p₀)_+.

### Nonnegative scores

Put δ=3163/50000000, p₁=p₀+δ, A=1+δ²/[p₀(1−p₀)], p₂=p₁²/(Ap₀). Since p₁²=Ap₀p₂ and (1−p₁)²=A(1−p₀)(1−p₂), the three product masses on each k-bit word satisfy w₁²=Aᵏw₀w₂. If G is the expectation of the nonnegative score then Cauchy–Schwarz gives G(p₁)²≤AᵏG(p₀)G(p₂). But

    A^336115 ≤ 1.7317245,
    G(p₀) ≤ e,
    G(p₁) ≥ f(p₁) ≥ .00039589178,
    G(p₂) ≤ e + f(p₂) ≤ e + .00080195615.

The four bounds contradict one another. The numerical checks in comparison.py use rational repeated squaring rounded upward to 35 decimal places. The pool module ScoreSeparation.lean proves the contradiction by applying the weighted square inequality at t=.253375. See [ScoreSeparation](../pool/modules/ScoreSeparation.lean). The import Pool.ProposalSeries provides the finite raw expectation notation.

### All signed scores

The expectation of any such score is a polynomial q in p of degree at most k, by expanding the probabilities of each word. This also covers a claim only for rational probabilities by continuity. With z=2p₀−1, φ=arccos z and s=sin φ, evaluate at

    tⱼ=πj/m,    pⱼ*=(1+cos(φ+tⱼ))/2,    0≤j<2m.

Take k=701, l=1049, m=k+l=1750. Put cᵢ=3(l−1)²+(2i−l+1)² for 0≤i<l, N=∑cᵢ² and wⱼ=|∑cᵢ exp(i·√(−1)·tⱼ)|²/(2mN). The weights are nonnegative and sum to one by orthogonality on the 2m equally spaced nodes. The weighted alternating sum ∑(−1)ʲwⱼq(pⱼ*) is zero. Indeed, multiplying q of trig degree ≤k by the squared modulus adds at most l−1 to its degree. Every frequency has absolute value at most m−1 before shifting by m, so none is divisible by 2m after the shift.

Consequently if 0≤q−f≤e, the alternating sum applied to q−f−e/2 has absolute value at most e/2. Evaluating f yields

    e ≥ R∑(−1)^(j+1) wⱼ max(z(cos(tⱼ)−1)−s sin(tⱼ),0) > 100484/10⁹.

The last inequality is checked with directed error bounds in signed.py. Put Q=10²⁶ and E=4(2m)²/Q. Use the Machin interval and seven Taylor terms to obtain one-step sin and cos at angle π/m with error ≤1/Q. Using their fixed point values, both tables extend by the second-order recurrence with a local rounding cost ≤1/Q. In the recurrence for the difference from the exact table, use the rounded cosine as the fixed parameter of absolute value at most one. The added perturbation from the parameter times an exact table value costs ≤2/Q. The second-kind bound then gives an error ≤E over the entire table. The estimates of z,s each have error ≤1/Q. For L=∑cᵢ, the squared modulus error is ≤6L²E since each component error is ≤LE and each exact component has size ≤L. The hinge argument error is ≤6E and the exact hinge is ≤2. The product error is ≤25L²E, as E<.01. Dividing by N and using L²≤lN gives the implemented deduction of 25lE before multiplication by R.

The [comparison](comparison.py) and [signed separation](signed.py) use the same column evaluator and regenerated tariff as the periodic controls. The working directory receives the evaluator’s temporary levels file. See [comparison.log](comparison.log) and [signed.log](signed.log).

The additional accepted module AlternatingScore.lean verifies the separation inequality over real weights for any balanced signed row of total variation one annihilating q. See [AlternatingScore](../pool/modules/AlternatingScore.lean). The exact trigonometric annihilation is the written roots-of-unity argument above.
