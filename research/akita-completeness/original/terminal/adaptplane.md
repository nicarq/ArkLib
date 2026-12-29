# Centering the L4 matrices at a paid response statistic

Use the weak root lift, p₃≥1/40 and the earlier hypotheses and exclusions of [shellprice.md](shellprice.md). The following bounds hold with the four residual inequalities below on the compared exterior, or with their averaged replacement at the end. No condition on the pattern of F is added.

| Joint event | Ordinary comparison | Using both comparisons |
|---|---:|---:|
| p₄<1/200 | exp(−91.56) | 2 exp(−91.56)<2⁻¹³⁰ |
| 1/200≤p₄<1/40 | exp(−76.57) | 2 exp(−76.57)<2⁻¹⁰⁸ |

These are sufficient conditions. **The residual inequalities have no probability bound here.** They concern the same source as the response statistic, including on histories removed by any stronger proposed rank tests. The comparison may always leave additional products unaveraged. Using both means the optional direct split of [leafplane.md](leafplane.md) with an estimate for each alternative. Run [adaptplane.py](adaptplane.py) after [shellcross.md](shellcross.md), [freepoint.md](../universal/freepoint.md), [slopeprice.md](../universal/slopeprice.md), shellprice.md and the earlier checks.

## Residual inequalities

Let χ be the full centered L2 response of [linearcombo.md](../universal/linearcombo.md), x=max(0,χ). Retain |χ|≤38 by freepoint.md, using its complete.md version on H₀. For the first two lines split at physical energy E of X₄ equal to 26,500,000. Apply the last line above that threshold in either estimate.

| r | Part | μ | q(x) |
|---:|---|---:|---|
| 0 | rarer tier through the split | .454 | 14.6+.62x+.007x² |
| 1 | other tier through the split | .176 | 19.7+.86x+.009x² |
| 2 | above the split | 0 | 24+1.12x+.014x² |

Use the two centered real matrices Cₖ* of leafplane.md, with μ as indicated. Use U from [coherent.md](coherent.md), the same fixed orthogonal projection in all three estimates. At each grade and ordered marks, for each k=0,1 choose any real symmetric V such that

    V ≥ Cₖ* − q(x) U,
    each diagonal mask-row block of V is positive semidefinite,
    V commutes with simultaneous signed shift by 64.

The order is positive semidefinite order. Choices on the center side must be measurable in its M marginal. The matrices in the all-mean calculation commute with that shift by the packing identity of coherent.md. One may take the indicated residual and add the negative parts of the diagonal blocks, or use any smaller subtraction before doing so.

Let D equal 1/√(1−γ) on the n marked mask rows and 1 elsewhere, with the same γ as in [pairedshape.md](pairedshape.md). Put u=nγ/(1−γ), R=DVD. Use γ=n=0 in grade 8. Require

    tr R                         ≤ 165+20u,
    tr R²                        ≤ 280+65u,
    λmax(U D R D U)              ≤ .97+.45u,
    ‖R D U‖²                     ≤ 5+3u.

The last norm is operator norm. By commutation and real symmetry both plane compressions are scalar on U, so the last two left sides can also use half traces of U D R D U and U D R² D U. All dimensions here count both conjugate halves. No eigenvalue of the original matrix has a fixed cap independent of χ.

In the full substitution C₀*=C₁*=C*. For each line it suffices to use the single matrix at t=.091 for all grades before taking D. Indeed the corrected raw quadratic increases with t, by its maximization over increments in [outerplane.md](outerplane.md). The row subtractions are unchanged. Thus V at the larger t dominates the required residual at every smaller t. For partial substitutions one can use both matrices at their actual t. Monotonicity is not needed on the reflected matrix.

## From the tests to a mask price

Write a,b,c,d for the four right sides, s=.525t, f an upper square root of b/2. Each eigenvalue of R occurs at least twice since the commuting shift squares to −I. Thus ‖R‖≤f. The checker verifies sf<1 throughout. For H and the inverse compression of coherent.md we may use

    H ≤ s a/2 + (−log(1−sf)−sf)b/(2f²),
    max(‖D U‖², ‖U D (I−sR)⁻¹ D U‖) ≤ 1+.15u+s c+s² d/(1−sf).

The determinant inequality uses the logarithmic series at positive eigenvalues and the quadratic upper bound on the remainder at negative ones. For the inverse expand through degree one with exact remainder s²R(I−sR)⁻¹R. The fixed projection has mass at most .15 on each row by fallback() in [quartic.py](quartic.py).

Let M(t,q) denote the resulting cost() with fixed grade and marks. It adds the H bound and leading(t,q) using clip 51 and the modified rates of coherent.md, with the second displayed bound as inverse factor. The mark savings are counted separately. Thus for either k it bounds

    γ Σⱼ rⱼ + log E_c 1_clip 1_marks exp(t cᵀ(V+qU)c)

with the individual savings rⱼ of coherent.md and prospective L3 masks c. The notation M(t,q) uses q as its second argument even though cost() takes a profile and x for computing q.

## Response bins

Use the partition in schedule(r,h,i) of the checker at line r, opening region h and grade i. The entries consist of an upper endpoint in quarter units of x, the step, an index in the trace list and an index in the free list. Both lists start at zero. The first interval includes x=0 and the rest are open on the left. Define the two lists by

    (λ,Δ) = (0,0), (1.5,6.37), (1.8,8.33), (2,11.82),
    (p,P) = (0,0), (3,18.11), (3.2,22.74), (3.3,26.16).

The first comes from [activity.md](../universal/activity.md) and slopeprice.md, including the stated image weights and subtracting the reference 7.03. The second uses no trace factor. On each interval [l,h'] let ρ=t/.096 and ε=1−ρ. Put

    Z = max over z=l,h' of
        M(t,q(z)) − ρ(λz−Δ) − ε(pz−P).

Then on that interval the two sign prices B₀,B₁ in the convention of coherent.md can be chosen with

    B=(B₀+B₁)/2 ≤ Z + ρ(λχ−Δ) + ε(pχ−P).

Indeed fix the exterior at its **actual** x and hold its V fixed. The log mask moment with V+qU above is convex and increasing in q. Bound q(x) by its chord on the interval and apply the two endpoint estimates to this same V. Neither V nor the mark events change in this interpolation. The individual marked probabilities still obey their prescribed bounds. The first interval uses zero slopes, so the conclusion holds also for χ<0.

## Allocation on the earlier measure

Both X=ρλχ and J=ε(pχ−P) are known on H₀. Use the allocation of outerplane.md with zero extra image score and exterior weight ω as in [noM.md](noM.md). In the M factor take the additive shift X−B₀+J and in an ordinary factor of type k take

    X + (B−X)/ω − Bₖ + J − J/ω.

Their weighted sum is zero. After charging the individual sign prices this leaves X+J in the M factor and at most X+J+(Z−ρΔ)/ω in each ordinary factor. As usual keep the necessary exterior inequalities until this use, with no requirement that the full ordinary event remain measurable at M. One may define unused Bₖ by the fixed-weight fallback of coherent.md.

At the interpolation from zero to .096, X supplies the trace slope λ and the trace charges beyond the reference cost at most ρΔ in total. The last terms in the ordinary factors together cost Z−ρΔ. At weight ε each branch only needs the unweighted earlier integral of exp(pχ−P) to be at most one. For this use the H₀ marginal of leafplane.md with the extra restriction of [complete.md](../universal/complete.md) from the last section of freepoint.md. Its tests are fixed in the image projections and the M marginal since all earlier readings through X₂ are held. Take the original reached earlier marginal with the independent binary substitutions, keeping the common restrictions needed by freepoint.md. Explicit outer charges lie outside. It dominates the ordinary and M projections as there. Drop later restrictions for the freepoint.md integral. On the separate trace side discard these extra indicators before the signed estimate. In particular no adaptive bin or matrix test enters that cancellation.

Thus per summand just add Z to the grade price of shellprice.md in place of its exterior budget, still charging the image inflation g(t). The sum over intervals pays for all slope choices. No extra partition fee is used.

## Steps and charges

The ordinary opening log price at step j is at most .622 j/60 up to 60 and .622+.726(j−60)/40 from 60 through 100. This follows by Hölder on the same restricted point law from [open12.md](open12.md) at steps 0,60,100. Use step 60 and log price −30.91 throughout the higher region. The step is evaluated using the grade and the earlier response. For fixed region and exterior the rate-39 grid tests in the classification use the step for grade 8. The secondary rate-32 tests use the step for the corresponding one-mark grade. As in [mixedcost.md](mixedcost.md), if the tests fail the next grade may use another step. Each marked probability bound holds at the prescribed test step since χ precedes the L3 tuple. The selected steps enter the same grid and rounding calculations of pairedshape.py. The partition into regions and grades is used separately in each line. The checker counts at most 256 interval entries in total, fitting [imagehash.md](../universal/imagehash.md).

Use the donor exclusion of shellprice.md. Its argument at the new split gives projection bounds 209√N and 305√N on z° respectively for lines 0 and 1. Thus the passage caps on z' become 710 coordinatewise and 625·224 in weighted absolute sum, and the checker verifies the absolute polynomial cost with this cap. In raw() use Jbound=625. At μ=.454 the Gaussian clip .292 in the later V estimate still suffices by t≤.091. Keep the same collision and restoration estimates. The shifted threshold and T₃ corrections use the corresponding μ. Above the split use the full saving .9j·10⁻⁶(26500000−25033103). These computations preserve the signed rate ceilings through noM.py. Sum the grade and interval prices with the common .001 log allowance. Include the external charges as in shellprice.md plus 2⁻¹⁴² and 2⁻¹⁸² for the extra restrictions.

## Averaged alternative

One can replace all four tests by the following moment per summand and ordered marks. Use arbitrary valid measurable Bₖ as in coherent.md, including its clipped conditional expectation itself whenever finite. Put

    W=B−Z−ρ(λχ−Δ)−J.

In the notation of leafplane.md it suffices that

    ∫ exp(pχ−P) [ ∫ exp(W/(ωε)) dν(H|H₀) ]^ω dν₀ ≤ 1.

The ordinary measure may retain the current interval indicator. Indeed at fixed H₀ the inner log times ωε can be added to J in the two shifts. This leaves exactly the displayed integral in the detached estimates, as in the conditional argument of leafplane.md. Zero fibers may be omitted. Under the scalar tests W≤0, so freepoint.md suffices. No statement about this tilted moment on the unrestricted exterior follows.

## Diagnostic

Run [adaptstats.py](adaptstats.py) with one or more runs directories. It uses the full substitution at t=.091, the recorded binary values and the block negative parts. It checks χ from the physical cells against the raw L2 response, then reports maxima of ratios to the four limits with negative values replaced by zero. The last profile uses q(x)−.9 in the subtraction. The two sets of 63 nonzero records gave maxima below .829, .637, .734, .772 respectively over all three profiles. These floating checks concern a hypothetical full substitution. They do not verify matrix rounding, rank or probability.
