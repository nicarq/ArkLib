# Including the two digit contrasts in the L4 comparison

Use the hypotheses, two joint events, energy split and grades of [orbitplane.md](orbitplane.md). This version keeps the average direction at **signed** χ and separates the rank-four contrast of [rolecap.md](rolecap.md). It gives exp(−91.00) and exp(−76.05) as upper bounds on the respective joint probabilities under the tests below, still sufficient for the two targets after doubling. **The residual tests remain unpriced.** In particular these estimates do not control arbitrary fluctuations about the projected digit means. Run [roleprice.py](roleprice.py) after the earlier checks, rolecap.md and [multirole.md](../universal/multirole.md).

## Six directions

Use U and q of orbitplane.md at signed χ. Set P=U+Q for Q of rolecap.md. In that note's upper bound d replace .0404 by .03822, calling the result d₀. Indeed in the full substitution the maximum of the three sums of weights in the three residue classes can replace 171W. The checker counts the image cells after removing one primary block per eight columns outside [208,224), doubling the counts on this interval. It checks the improvement using the actual weight bounds at t=.091. Use d₀ as defined even on partial comparisons. No claim on a partial matrix is needed for this choice.

For each sign and grade choose 0≤v≤d₀ and a matrix V with the block positivity, shift symmetry and measurability of [adaptplane.md](adaptplane.md), requiring

    V ≥ Cₖ*−q(χ)U−vQ.

The tests are applied before seeing the prospective tuple. Keep D,R=DVD and u from that note. Put h=1 in the negative part below and on any schedule interval ending above 26, and h=0 otherwise. Require

    tr R ≤ A−3 min(v,15),       A=145+20u,
    tr R² ≤ L,                  L=245+65u+90h,
    P D R D P ≤ C P+1.9 Q,     C=.60+.45u+.75h,
    ‖R D P‖² ≤ W,              W=5.5+3u+3h.

The plane and the admissible upper bounds are measurable through the same data as in orbitplane.md. Neither Q nor its coefficient uses a prospective mask. The choice v can be smaller than the contrast estimate.

## Three parts

Use y,z,ℓ,τ from multirole.md and put ω=|ℓ|+|y|+|z|. Every fixed signed version of ω has the trace prices of [maskshare.md](../universal/maskshare.md) and pure prices of [sharedpoint.md](../universal/sharedpoint.md) by exactly the sign argument of multirole.md, taking the two magnitudes equal. The extra cut ω≤37 costs at most 8 exp(30.86−3.6·37) and implies the signed cutoff at all trace slopes. Keep also |χ|≤36.25 and τ≤85, each at cost 2⁻¹⁴². Write T(x)=2.3x+7.

* The central part includes χ<0 with ω≤7, at x=0. Also include χ≥0 with τ≤max(21.95,T(χ)), at x=χ. Use the original χ prices and zero slopes on the first interval.
* For χ<0 and ω>7 use the negative part with x=ω. Sum the eight signed prices, at the slopes in negative_steps().
* For all remaining histories use the auxiliary part, with x=(τ−7)/2.3 in (6.5,780/23]. Here 0≤χ≤x. Sum the eight signed prices of multirole.md at trace multiplier 1 and pure multiplier 1.5. Thus the gains before interpolation are T(x)−13.36 and 1.5T(x)−26.47.

Use the same allocation and earlier comparisons as orbitplane.md separately on each part, with the respective signed linear scores fixed in the earlier marginal. The sign and part indicators can be discarded before using the corresponding scalar estimates. Each part uses separate opening regions through x=20 and combines them above 20 as there. Use the corresponding schedules in the checker. The distinct line, opening region, grade and step tuples number at most 256. These determine the tilts for [imagehash.md](../universal/imagehash.md). The subdivisions and signed prices only affect the integration of earlier data and the mask classification.

## Cuts on the original source

Write Y for the clip on ‖Uc‖². In the central part retain the cuts of orbitplane.md and use its 50 cut on [−7,0]. In the negative part take 55. In the auxiliary part use the last applicable entry in acaps, paying for the lower endpoint using the better of the two pure bounds on τ, summed over eight signs. In the actual integration use the clip at the lower endpoint of the schedule interval. The maximum squared row amplitude over all signed arguments is below .205. Thus B≤32 still suffices for the gradient estimate and .205·3/256 bounds the fourth power sum in the negative part. On intervals where .625+χ/21.75 is positive the endpoint rule for the shape parameters is unchanged.

Also retain ‖Qc‖²≤Yq in the negative and auxiliary parts respectively, with

    1.96 Yq = 111.8+21.86−3.3ω,      1.96 Yq = 112+26.47−1.5τ.

Indeed at pair (p,z₀) of index six starting at zero in [plainprice.py](plainprice.py), integrate the Gaussian field for 1.96Q on just the first six mask rows. This costs z₀/2−2 log(1−3.92p). Combine with the respective pure price, paying for eight signs. The cuts only involve the original earlier data and prospective tuple. Pay 40 for first selection as usual. The checker sums the charges before integrating on any substituted law.

## Conditional mask bounds

Use f≥√(L/2), J=1/(1−sf) and

    H=sA/2+(log J−sf)L/(2f²),
    k=1+sC+s²WJ,   kᵤ=k+K u,   kq=k+1.9s,

where K bounds the mass of U on a marked row. Use .205 when needed. On the support of P the compression of D(I−sR)⁻¹D is bounded above by kᵤU+kqQ by the inverse expansion of adaptplane.md. Here Q only uses unmarked rows and is orthogonal to U after row weighting. The same estimate holds at any smaller nonnegative s by the same expansion. In each bound below subtract 3·.525t min(v,15)/2 from the result for the trace saving.

First use s=.525t. In the simple price of orbitplane.md with H and rate multiplier kᵤ, add −2 log(1−sv kq) whenever the argument is positive. This follows by independently linearizing tvQ and using the displayed block bound on the combined field before performing the Q integral. The shortened U field uses the same bound.

A second option in grade 8 uses s=.566t. In the angular price of orbitplane.md again add −2 log(1−sv kq), with the following check. Write M=V(I−sV)⁻¹ and g=mB b+η for the envelope gradient there. Then Qη=0 since the first six rows of the base field are identical and the same padded envelope is used at every site. The Gaussian replacement is valid on V+vQ. Its determinant increases by at most the stated amount by the rank update. For v>0 the new translated quadratic divided by t is

    sup over w in Q of (g+w)ᵀM(g+w)−(1−sv)‖w‖²/(s²v).

Completing the square gives the inverse update, using Qg=0. With D=I here, the part on mB b+w is at most (C+sWJ)m²B²+(C+1.9+sWJ)‖w‖². Its cross term with η is bounded by

    2√W J ‖η‖ √(m²B²+‖w‖²).

Use the tangent in ‖w‖² at zero. The extra coefficient after the subtraction is nonpositive if

    sv (kq+s√W J ‖η‖/(mB)) ≤ 1.

The checker uses ‖η‖/(mB)≤1024√b₆/6 by the gradient estimate. At B=0 use η=0. The part on η alone retains the old fJ bound. This proves the angular estimate.

The function detached() uses s=.525t and κ=.2625. Take a pair (p,z₀) of plainprice.py on the first six rows and κ on the others with their usual mark powers. The determinant still costs at most H before the trace saving. Indeed increasing the variance on any one row increases the determinant price by the Schur complement formula since the effective diagonal quadratic is its positive semidefinite block plus a positive semidefinite correction. The linear covariance after substitution is (S⁻¹−2tV)⁻¹ with S the substituted diagonal covariance. Relative to κD² the inverse input covariance has increased by at least (1/p−1/κ)Q. Thus on P the new linear covariance is at most

    κkᵤ U + Q/Bq,     Bq=1/p−1/κ+1/(κ kq).

This follows by the inverse update within P, which adds (1/p−1/κ)Q to the inverse compression. Remove nonnegative amounts a≤tq and b≤tv at the two clips, then integrate both remaining fields. Beyond H the price is

    aY−log(1−2κkᵤ(tq−a)) + z₀/2 + bYq−2 log(1−2(tv−b)/Bq).

The checker chooses the minimizing b for the chosen p. Real-valued trials select p only. The resulting cost before trace saving is increasing in v with derivative at least t min(Yq,4/Bq), hence above 3·.525t/2 since Yq>1 and p≥.225. The other two prices also increase even after the trace saving, by their determinant terms. One can consequently use any indicated upper bound on v in these estimates.

## Interpolation in the two coefficients

At fixed actual V,U use joint log convexity in q,v. Suppose a convex combination of pairs (qᵢ,dᵢ) dominates (q,v) coordinatewise. Reduce the dᵢ if needed to make their weighted mean v. Apply the endpoint bounds to this same V. In their trace terms the common saving is at least the mean saving by concavity of min(v,15). This remains true when different estimates are used at the endpoints since the common saving uses only .525t. Increase the reduced dᵢ back to their bounds in the final prices by monotonicity. Thus all chords below apply before the same affine slope subtraction as orbitplane.md.

For χ≤0 and x=ω one has d₀≤.03822(7.733+x)². Check the convex quadratic on the half octahedron |ℓ|+|y|+|z|≤x, χ≤0. The vertices are single negative entries or opposite half entries. A negative ℓ gives the stated bound. A negative periodic entry gives at most b²+1.22x² in the bracket of rolecap.md, sufficient since .22x<2b. For opposite half entries the vector added to (b,0) has length at most x. With one periodic entry its two absolute components are at most .8x and .47x. With two they are at most .05x and .93x. Also q(χ)≤max(q(0),q(−x)). In the negative part interpolate on quarter intervals at a common clip Yq from the lower endpoint or larger. These subdivisions use the maximum with a common slope and step, with no extra sum.

On a central interval use the vertices of rolecap.md with the new coefficient and the indicated τ bound, splitting at 6.5. For the first interval also include the preceding negative bound through ω=7. This is crange(). Interpolate q at the endpoints, including negative χ by q(0).

For the auxiliary part at fixed x maximize over 0≤χ≤x and τ≤T(x). In coordinates (ℓ,y,z) this is a weighted octahedron cut by two parallel planes. Its vertices lie on one of the planes or are original octahedron vertices. At χ=x use crange(). At χ=0 use the opposite half-entry bounds with the actual weights. The largest required bound in the bracket is

    (7.733+1.6u)²+.75(16u/15)²,   u=T(x)/5.2.

Indeed one periodic entry has size T(x)/5.2 when paired with ℓ. Two opposite periodic entries each have size T(x)/6.4. Their real increment is at most .10u and the absolute digit difference is at most 1.74u, giving a smaller quadratic bound. The only possible positive original vertices inside the slab have χ=T(x)/3.2, since T(x)/2>x. For these replace 1.6 by .6 and use u=T(x)/3.2. Include this formula throughout each interval meeting x≥70/9. These three formulas together with their q bounds are convex in x on each interval, so again use endpoints. In detached() use the auxiliary clip Yq at the lower endpoint.

## Diagnostic

Run [rolestats.py](rolestats.py) on both sets of 63 nonzero records. With the same hypothetical full substitution as orbitstats.py, v=d₀ and a subtraction smaller by .65 on line 2, the four ratios were below .921, .598, .966, .644. The third ratio uses the largest eigenvalue after subtracting 1.9Q. These are floating diagnostics only and influenced the selection of the limits.
