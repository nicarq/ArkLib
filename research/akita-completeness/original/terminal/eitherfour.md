# One detector suffices on the original rare domain

For the two [RetryEstimates](../TierBudget.lean) bounds of [retryfour.md](retryfour.md), the following removes the entire moderate profile from the **original** domain of [singleopening.md](singleopening.md), and still covers the larger squares of [onetrace.md](onetrace.md). At every earlier record choose the rare contrast coefficient and keep the rare compression of onetrace.md. Write A=√(270+45h) and a=‖R₀‖_F there, in complex coordinates.

* If a≤A there is **no test at all on the moderate profile**.
* If a>A keep just the moderate square ‖R₁‖_F≤A for some permitted moderate coefficient.

Thus one still has a square condition, now the disjunction of the two earlier ones. Every witness from retryfour.md is sufficient. The weak lift and other hypotheses and exclusions of that proof remain. No probability of the compression or of missing both squares is claimed. The rare joint price remains below 2⁻¹³⁰, and the integral over lowerFourth below 2⁻¹³⁷, on the identical law and intersections of retryfour.md. Run [eitherfour.py](eitherfour.py) after its checks.

## Changing the positive moment

Use L=27375000. The same cap 288√N on ‖Πz°‖ still holds for the first positive moment X, by the checked inequality with this L. Keep exactly its pricing steps and bound. Indeed on a≤A only the original rare detector is used there. On larger squares the original second branch still applies. Use the same uniform upper price on each chord, with no sum over the two alternatives.

For Y and the upper tail H on a>A use the prices of retryfour.md. On a≤A price W(.176) and its high-energy variant with the **rare** detector steps and a separate pricing schedule below. Both alternatives are defined before the prospective tuple on the same earlier record as the matrix tests. Sum the two upper bounds for Y, and likewise for H. Thus the earlier test can be dropped on each branch after applying the corresponding ordinary estimate. This does not require the low or signed comparisons to preserve the alternatives. The interpolation of retryfour.md works unchanged because it uses just 40≤jᵢ≤95 on each actual path.

## Bounding the changed response Gram

Now work only on a≤A. Use Y′,Y₀,N=Y′−Y₀ of onetrace.md with the *same* rare column weights. Y′ enters the comparison at μ=.176 with the rare detector rate. Its data impose no test. Write q=q₀, v=v₀, B=qU+vQ, λ=.525 and k=1+λ. Since .656k≥1,

    0≤N≤λY₀,      rank N≤1,
    R=off(Y′−kB)=R₀+off(N−λB) ≤ kR₀+λD I.

Here D=10.65 bounds all diagonals of Y₀ by [rarecolumns.md](rarecolumns.md). The last inequality follows by subtracting the diagonal from N−λB≤λ(Y₀−B) and using diag N≥0. Write q*,v* for common upper bounds on q,v on the interval. The following estimates follow directly,

    −l I ≤ R ≤ f I,       f=kA+λD,      l=A+λ(D+max(q*,v*)),
    ‖R‖_F ≤ J=A+λ√((D+A+max(q*,v*))²+q*²+2v*²).

For the lower bound drop N and the nonnegative λ diag B, then use diag N≤λD I. For the norm, off is a contraction. The cross term in ‖N−λB‖_F² is nonpositive. The rank bound gives ‖N‖_F≤λ‖Y₀‖, and Y₀≤R₀+B+D I.

For the rare compression use G and s₀ from [actualprice.md](actualprice.md) and set

    F=max(1/s₀,A/.999,(1/s₀+√2 A/.999)/2),
    M=kF+λD,       c(g)=kg/(1+g/F)+λD.

The actual inverse argument there is at least 1/F. The resolvent x/(1−s x) increases in s on its positive-inverse domain. Passing to 1/F and applying the Schur formula of onetrace.md therefore gives

    R ≤ M(I−U−Q)+c(G)U+c(G+1.9)Q.

Put T=t/u as there, with σ=.2625 and S=2σT. The checker takes Sf<.987. For the compression of R(I−SR)⁻¹ on U,Q use the following bounds, at g=G and G+1.9 respectively. If SM≤1 take c(g)/(1−Sc(g)). This follows by inversion for SM<1 and continuity at equality. For SM>1 put b=1/M and take

    (1−bf)(1+bl)c(g) / ((1−Sf)(1+Sl)(1−bc(g)))
      + (S−b)fl / ((1−Sf)(1+Sl)).

Use the previous argument first at b, then the secant of [maskpower.md](maskpower.md) on [−l,f]. These estimates hold together in operator order on the full sum of the two subspaces.

## Determinant and count

The residual determinant costs at most

    (−log(1−Sf)−Sf)(J/f)²

by zero trace and the increasing normalized remainder in maskpower.md. Use the additional count charge of onetrace.md with w=2Tf, norm bound J, and

    X=[2T(A+λ(.454q*+.817v*+24.6))]²

as upper bound on the sum of the squared row shifts rⱼ². Indeed let aⱼ be the norm of the j-th row block of R₀, and eⱼ,dⱼ the row norms of U,Q respectively. Before multiplying by 2T, the lower eigenvalue bound on that block has magnitude at most aⱼ+λ(eⱼq*+dⱼv*+Dⱼ) by the proof of the lower bound above. The four vectors of coefficients have Euclidean norms ≤A,.454,.817,24.6 by the square and [rarecolumns.md](rarecolumns.md) with the row amplitudes of onetrace.md. The checker also verifies 2T(A+λ(.205q*+v*/3+D))≤6.25 and the count parameter ρ<.30. Use the original activity and diagonal costs. The q,v terms have constant diagonal on each row and so introduce no new variation.

## Prices on the changed branch

For Y on a≤A use the original rare intervals of [actualprice.py](actualprice.py) including the boundary at 4. The detector rates agree through the first two intervals. Keep those intervals' trace and pure slope choices, low coefficients and widths. Use pricing steps

    central     54 54 48 44 42 42 40 40 40 40 40 40
    negative    52 42 40
    auxiliary   52 48 44 42 40 40 40 40 40 40 40.

Use the ordinary factor with the single-opening multiplier 1+exp(−30.91). At its endpoints multiply both plane and contrast coefficients by k before splitting off the low terms. This follows by applying the same convex interpolation to kB. Keep the original unscaled plane saving, a lower bound since k≥1. The contrast saving uses the scaled coefficient, with the same slope argument as in actualprice.md. The bounds q*,v* before scaling take the largest over the interval. In the auxiliary part use the maximum of the three bounds of onetrace.md. In the negative part take the full interval for these bounds, while using unit chords for the prices.

Use only simple and detached estimates from [balancecurve.py](balancecurve.py), with the compression bounds above divided by u. Apply the detached trial also when the unscaled upper contrast exceeds 14. For that purpose allow the additional central clip of retryfour.md on all χ>0, at the same one-sided charge by exactly its unrestricted scalar bound. Use the existing negative and auxiliary clips. All are taken at the left endpoints as before.

The common X price, the sum of Y prices and the sum of the corresponding upper-tail prices are charged as in retryfour.md, using L in the savings. Keep all exclusions just once. In the interpolation use B₁≤exp(−47.5) for the sum. Every other term is unchanged. This proves the two joint estimates without any new exclusion or probability assumption.

At the level of the matrix inequalities, take χ=0, v₀=0 and R₀ equal to the row-seven third-harmonic example of onetrace.md at complex Frobenius norm √270. Set Y₀=3I+q₀U+R₀ and Y₁=Y′=Y₀+.1U. These positive matrices obey the rank and ratio comparisons. The original rare square and compression hold since the third harmonic is orthogonal to the first and its diagonal was subtracted. For every v₁, R₁=R₀−off(5.25U+v₁Q). The subtracted matrix is orthogonal to R₀ in Frobenius inner product, and nonzero already on the last six rows. Thus the moderate square can fail. This distinguishes the tests without claiming that these data occur on a path.
