# Absorbing the physical trace for every image choice

Use the original fp32 experiment, weak lift, prior hypotheses and exclusions of [roleprice.md](roleprice.md). Apply [spectrumcap.md](spectrumcap.md) and use its actual count weights in C*, with full count weights in C₀* as in [leafplane.md](leafplane.md). This includes every partial choice allowed there. The following version removes **the upper tests on tr R and the signed diagonal sum**, including the physical diagonal maxima of [rowanchor.md](rowanchor.md). It uses the variation within each row. The remaining matrix and variation tests are still unpriced. The two conditional joint bounds are exp(−90.99) and exp(−76.04), sufficient even on doubling. Run [traceplane.py](traceplane.py) after the three checks above.

## Tests

Keep the schedules, earlier scalar cuts and prospective mask clips of roleprice.md. Write β=31/128, ε=.015 and α=1−ε. For each type k=0,1 choose 0≤v≤d₀ as there. With U and Q as there, decompose the real matrix

    Cₖ* = α(q(χ)U+vQ+V) + diag(e+Δ).

Choose e constant within each mask row, Δ of sum zero in each row and V of zero physical diagonal. In particular αV consists of the off-diagonal entries of Cₖ*−α(qU+vQ). Keep the shift symmetry, measurability and the bounds on the diagonal blocks Sⱼ of V from rowanchor.md,

    tr Sⱼ² ≤ 8,      Σⱼ tr Sⱼ² ≤ 42.

Keep the last three tests of roleprice.md on R=DVD, allowing the combined marked compression test in rowanchor.md. Require also

    ‖DΔ‖² ≤ 2.

Here D applies the mark rescalings of roleprice.md. These conditions can be used separately on each type. Neither e nor tr Cₖ* has a cap. The diagonal of each of U,Q is constant within a row, so Δ is simply the centered physical diagonal of Cₖ*.

## The diagonal cost

For any vector b of sum zero within one mask row,

    log E exp(Σᵢ bᵢ cᵢ²) ≤ .45+.127‖b‖²

under its prospective law. Enlarge the colex prefix sum to the whole size-31 shell. In [envelope4.md](envelope4.md) use a=β/(1−β) and positive factors exp(bᵢ) in the elementary symmetric function. Put g(x)=log(1−β+β exp(x)). Since g″≤1/4, Σ g(bᵢ)≤‖b‖²/8. The corresponding count variance V is the sum of β(1−β) exp(bᵢ−2g(bᵢ)). By Jensen it is at least V₀ exp(−‖b‖²/512) with V₀=128β(1−β). The count bound F(V) thus costs at most F(V₀) exp(.63‖b‖²/512) by [quartic.md](quartic.md). The constant log of F(V₀)a⁻³¹(1+a)¹²⁸/2⁹⁸ is below .45. The checker sums its series through index 79 with the last term repeated to cover the tail.

Extract the e contribution exactly and apply Hölder with powers α, ε to the rest of the mask expectation. In the first factor use the mask proof of rowanchor.md at rate t on qU+vQ+V. In the second keep only the mark restrictions and price the diagonal. At a marked row apply Hölder with weights γ,1−γ to that indicator and its diagonal exponential, using the same per-mark probability bound as before. Thus both factors have the original mark saving. Beyond these savings the second factor, including its outer power, costs at most

    H=12·.45 ε + .127 t² ‖DΔ‖²/ε.

The first factor pays the old roleprice.md estimate **before** its contrast saving, minus

    A₀=min_p (ptA−extra(t,γ,n,p)),

where p=.2625 in the simple and detached bounds and .283 in the angular bound, the latter available only without marks. Here extra denotes the cut and activity cost of rowanchor.py for that estimate. Indeed the trace of R is zero. The remaining upper log after removing mark savings is nonnegative, so one may round its outer power up from α to one. To see this, the determinant remainder, cut costs and activity constants are nonnegative. For the plane integrals the full Gaussian radial density is multiplied by upper factors at least one. The shortened arguments pay a nonnegative clipping term and the upper scalar envelopes there are nonnegative. The detached Gaussian factors also have nonnegative log. This applies to the estimates used in the chords as well.

## Accounting for the contrast

The extracted diagonal log equals

    βt (tr Cₖ*−2α q(χ)−4α v).

Keep 2α q(χ) at its actual value or a lower bound. Use 3.6v of the last saving in the endpoint prices. This gives at least the old saving 3·.2625t min(v,15). Moreover, the full linear saving 3.6βtv is valid at the **upper contrast endpoints** in the interpolations of roleprice.md. The price before that saving increases with derivative at least .9t in v. For the detached bound use Yq>1 and 4/Bq≥4p≥.9. For the other estimates the independent rank-four determinant gives at least 1.05t. An endpoint with a finite determinant or angular bound at its upper v can use the same option at all smaller v. Since 3.6β<.9, reducing endpoint contrasts to achieve the actual mean v and then raising them in these adjusted upper prices is valid. The q chords need no adjustment, as their trace saving uses the common lower bound on the actual q.

In the negative part keep the extra saving, in units βt, of

    L=3.6y−(3·.2625/β) min(y,15),     y=.03822(7.733+x)²

at each quarter-grid endpoint x. This is in addition to the old saving already in detached(). On the other parts set L=0.

## A column bound independent of the choice rule

Write a=(a₀+a₁)/2 for the actual restored energy score in [outerplane.md](outerplane.md). For column j let m be the number of extra averaged cells beyond the first 62 products and k its full count. The number of retained T₂ cells is k−m. Let p be 2 on M and 1 off M. In units βt write g(m,p) for that column's determinant remainder from spectrumcap.md. Put

    w=2t(85/4)/10⁶,    z(m,p)=1/(1−wpD_m)−1,    δ=z(4,1),    u=224/10⁶.
    g(m,p)=12152 (85/4) m wp B_m /(2·10⁶ β(1−wpD_m)).

For each column fix rⱼ between 0 and δ **before the exterior**, as in geometry() of the checker. This depends only on the fixed counts k,p, the number m₀ of extra cells among the 126 and the rate. For an individual retained cell let E be its energy and define

    Y=(54.25t/10⁶) Σ_retained (rⱼ−δ)(E−4816).

We claim

    βt (tr C* + Σⱼ g(m,p)) ≤ tδ(a−1090)+Y+βt C(t),

where C(t) is the second result of charge(). In fact if Eⱼ is total physical column energy after mean substitutions, tr C*≤u Σⱼ z(m,p) Eⱼ. This follows by dropping the nonpositive projection and summing the 128 shifts, with total weight 224. For the restored score a/β use u times the sum of Eⱼ plus 4760 per extra averaged cell by the linear trace restoration. The binary entries can use their actual energy here and can be upper bounded later.

Subtract tδ(a−1090)+Y. In units βt the common constant is δ(1090/β−u·4760·1904). At column j the remaining contribution besides g is at most u times

    (k−m)(4816 rⱼ−56δ+14336(z−rⱼ)₊)
           + (z−δ)₊ (7·14336+4·56+224).

Indeed every retained cell costs (z−rⱼ)E+4816rⱼ−56δ after taking out the common constant. Its energy is at most 224·64. The other cells cost (z−δ) times their energy. This coefficient can be positive only on M. There are six response cells, one opening, up to four mean images and one binary cell on M, by [StockSource.lean](../StockSource.lean) and the layout of [e4.md](e4.md). Take a separate maximum at each column over m₀≤m≤k, including g inside that maximum. This proves the claim. In particular no image comparison requires knowing the selection rule after reinsertion.

## Earlier interpolation

Use ρ=t/.096 and ρ′=ρ(1+δ)<1. Write F₁ for the trace gain λx−Δ₀ used in the schedule of roleprice.md, and F₀ for the pure gain. On the auxiliary part these gains are T(x)−13.36 and 1.5T(x)−26.47. In the shift allocation of [adaptplane.md](adaptplane.md) use ρ′ and 1−ρ′ for the two gains. Transfer the additional terms

    Hₖ=tδ(aₖ−1090)+2kY,      k=0,1,

to the respective trace factors. Explicitly, take the log prices before mark savings as Bₖ, adding the actual determinant remainder βt Σ g wholly to the ordinary branches with reciprocal total ordinary weight. Equivalently include twice that remainder in B₁. In the zero-sum shifts use Bₖ−Hₖ in place of Bₖ and their half sum in place of B. This is valid because H₀ uses only the fixed center and rates, and the type-one weight is 1/2. The shifts leave the terms Hₖ on the trace side. Their mean removes exactly tδ(a−1090)+Y above.

After interpolation the response and opening terms of the trace at .096 have the same coefficients as before. Each remaining centered image coefficient is multiplied by (1+rⱼ)/(1+δ) in [0,1]. Reinsert the selected images in this branch as in leafplane.md with these same fixed multipliers. The lower comparison there uses only the maximum coefficient, so it still holds. The seven-list upper comparison then follows by convexity from zero of each centered grid log moment, since it is nonnegative and nondecreasing on the positive ray. Structural zeros only decrease this price. On the inactive alternative the original saving remains, since before interpolation each such retained image has at least its original rate t. Keep the absolute Z,V assignments of [noM.md](noM.md) before the interpolation. The rates after dividing by ρ′ and the response weights can only decrease, so the original moment charges cover them by convexity from zero as in outerplane.md. No adaptive test is inserted in a signed comparison.

Relative to the old grade terms the change of interpolation therefore costs at most

    ρδ(7.03+F₀−F₁).

As in adaptplane.md the old scalar endpoint argument applies whenever

    H+βt (C(t)−2α q(χ)−L)+ρδ(7.03+F₀−F₁) ≤ A₀ + g_old(t),

with g_old from leafplane.py. Here L and the affine gains can use the same endpoint in each chord. Use the minimum q on the central interval, including χ≥−7 on its first interval, q≥9.9 everywhere in the negative part and q≥q(0) on the auxiliary part. The checker verifies this inequality throughout, printing the smallest allowed squared variation for each part and line. It then allows the additional spectrumcap.md exclusion. This proves the claimed transfer for arbitrary F under the remaining hypotheses.

## Pairwise tests

One can require just the arithmetic means across the two types of ‖DΔ‖², the total Σⱼ tr Sⱼ² and tr R² to meet their respective limits 2, 42 and L. Keep the individual 8 limits on the blocks. In this version require also λmax(R)≤f separately on each type, with the original f≥√(L/2) used in roleprice.md. The other tests stay separate.

In fact for x≤sf<1 the quotient (−log(1−x)−x)/x², extended by continuity, equals the integral of u/(1−ux) from 0 to 1. Thus the determinant bound at either s is affine in the actual tr R² with the old coefficient. The inverse expansion needs only this upper spectral limit and the compression tests, since the inverse has norm at most J. The angular term quadratic in the gradient error uses the upper bound R(I−sR)⁻¹≤fJ I. For the anchor cuts take the same trial sizes for both types as in rowanchor.py. With these fixed, their costs are affine in the unmarked and marked sums of block squares, with the same upper coefficients. Their means are bounded by the same respective budgets as there. H is already affine in squared variation.

Use the actual valid individual mask prices in the allocation, or upper bounds obtained by minimizing the available options separately. In particular the center price need not use any type-one data. At each chord endpoint upper bound the half sum by using the same option on both types, namely the one used by the original checker there. All the affine terms just described are then covered by the averaged tests. The rest of the proof uses only this half sum. The individual tests imply the new ones by eigenvalue pairing as in adaptplane.md.

## Diagnostic

Run [tracestats.py](tracestats.py) on the two runs directories of roleprice.md. The full choice at .091 and .05 gave ratios below .018, .648, .659, .949, .751, .736 on the 126 records for squared variation, tr R², the two compression checks, total squared block norm and maximum squared block norm respectively. It uses the smaller non-tail limits and the same marked compression check as rowanchor.md. These are floating diagnostics at the indicated rates only. Neither the choice's availability nor probabilities of the tests follow.
