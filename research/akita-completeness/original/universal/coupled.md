# Charging the paired low digits and 82 image products together

This removes 82 actual T₂ products from the residual test for [four draws](fourdraw.md). It also removes those products and both low digits from the maximum in the [mixed two-event test](rotationgain.md), leaving its count to bound. The two uses share a common exceptional mass. The argument needs the 4+4 sources of [tiltedsource](tiltedsource.md), with arbitrary native rank. Other source patterns and the remaining residual tail are open. There is no modification to the prover or verifier.

## Statement

Fix the input and ordinary query and fix a passing root proposal before setup. Use [the fresh submeasure](outputlaw.md), writing S for the first three passes and p₃ for L3 admission. One can fix the fresh L1 point throughout. Average these bounds over such proposals and points with their original weights. Never divide by a passage probability.

Use Vⱼ of [rotationgain](rotationgain.md) with the binary allowance 224 on 80≤j<272. Let nⱼ be 10 for j<80 and 9 otherwise. Set p=171j mod 512. Use the five classes g obtained by dividing p at 0,64,192,320,448,512. For each class require four disjoint late pairs and four disjoint earlier groups on distinct L2 mask rows as in the five-class 4+4 line. The two late products on each such row need whole active native packets. Each earlier group supplies a fixed nonzero T₁ multiplier at t<65 on each side, either on a common mask row or on distinct rows with zero opposite multiplier. All choices precede setup. No rank or surjectivity hypothesis on the native matrix is needed. For example at least 981 occupied blocks suffice for the late part alone.

In the physical energy vector e put

    Lⱼ = e[3p] + e[3p+1536],    Yⱼ = Lⱼ−9632.
    B = {160,…,229} ∪ {124,…,129} ∪ {134,…,139}.
    Bⱼ = {i∈B : (30+i) mod 64 = floor(j/8)},    dⱼ = |Bⱼ|.
    Iⱼ = ∑_{i∈Bⱼ} e[3312+8i+(j mod 8)].
    Tⱼ = Vⱼ−Lⱼ−Iⱼ.

Thus dⱼ is one or two. The residual Tⱼ includes the middle and high cells at their [actual addresses](../columns.md), the opening, the remaining images and the allowance. Its law can depend arbitrarily on the charged terms. Write a=5170, b=9632, r=20087/20000 and define

    Rⱼ = Tⱼ−(nⱼ−2−dⱼ)a.

Take the pre-setup structural flag σⱼ of [grouped](grouped.md) for the first i∈Bⱼ with i≥160. This is the selector of rotationgain. Set Pⱼ to that note's price at Vⱼ using single.txt for σⱼ=0 and direct11.txt or direct12.txt for σⱼ=1 according to type. Divide billionths by 10⁹, round Vⱼ up to a multiple of 50 and extend by 512. Use u₉=.816, u₁₀=1.8336. A column is active here if Pⱼ/uₙ>.36.

For h=(h₁,h₂,h₃,h₄) let Dₕ be the maximum of 0 and

    ∑ⱼ∈A (Rⱼ−hₖ)

over nonempty subsets A of k≤4 active columns within a class. The following bounds include the exceptional mass, in units of 2⁻¹³⁶.

| h | E_fresh [1_S 1{p₃<1/40} r^(−Dₕ)] |
|---|---:|
| 1024, 1024, 1024, 1024 | < .012 |
| 4200, 2600, 1850, 1400 | < .50 |

One can enlarge Dₕ by using all subsets without the activity restriction. Either bound controls the ordinary bad-admission mass where Dₕ=0. On the same good event G used for both rows,

    max Rⱼ ≤ 3750    implies    max Vⱼ ≤ 72000.

In particular this last implication applies to the mixed test with its unchanged exceedance count. G depends on the 4+4 comparison and costs less than .012 in the same units. These are alternative ways to reduce the remaining estimates.

## Image moments retaining earlier readings

For a fixed k-subset A in a class, let

    β = ∏ⱼ∈A r^[Iⱼ−a(dⱼ−σⱼ)],    J = ∑ⱼ∈A Yⱼ.

Each i in the union of Bⱼ is a product. Collect products by band i mod 10 and family, raw i≥160 or opening i<160. Let cₗ count plane occurrences (j,i), j∈A and i∈Bⱼ, in groups with exactly ℓ distinct products. Products with the same tile use distinct bands, so ℓ≤k. Denote the count vector by c.

Let W be the sum of squares of 128 independent uniform digits from −8 to 7 with weights 1,2,2,2 repeated. Put ρ=2³²/(2³²−99). Define for finite q≥1

    M(q) = max(1, (ρ¹²⁸ E r^(qW))^(1/q) r^(−a)),
    M(∞) = r^(14336−a),    B_c(q) = ∏ₗ M(qℓ)^cₗ.

On the common [heldbands](heldbands.md) submeasure, for every nonnegative function g of any two fixed earlier T₁ readings F,

    ∫ β^q g(F) ≤ B_c(q)^q E g(F).                             (1)

The right uses the original F marginal. For q=∞ simply use β≤B_c(∞). Indeed, select uniformly one product per group. Replace β^q by the product for the selected images only, with each exponent multiplied by the size of its group. Its geometric mean over selections is β^q. Apply Hölder with the common factor g. For each selection heldbands gives independent uniform field products apart from structural zeros, also independent of F, since every opening here uses b≥4. Lift each field coefficient to a uniform 32-bit grid at density cost ρ. The digit planes in this comparison are independent. Charging ρ¹²⁸ per plane covers every 128-word product used at least once. For structural zeros the factors are either one for the designated σ or r^(−a) for any further zero before raising to powers. The maximum with one covers these. This proves (1) including the constant case g=1. It asserts no independence between β and J.

## A joint signed moment

Intersect the heldbands submeasure with the paired [threeanchors](threeanchors.md) submeasure of tiltedsource before sampling the L1 and L2 masks. This is a common submeasure for all A. In this section keep L1 passage and drop L2 admission, extending the low digits periodically by [weighted40](weighted40.md). Write ∫₁ for this integral. We will bound ∫₁ β Jⁱ for i through 192, including odd i.

Translate the low residues by eight. As in [dyadic](dyadic.md), 2(x−8)²−43 on residues 0,…,15 has nonnegative Fourier coefficients. The translated Jⁱ therefore has nonnegative Fourier coefficients a_ξ for every i. At fixed setup and L1 masks take absolute values of the independent L2 mask characteristics. Drop factors outside the selected sources and use the arithmetic-geometric mean separately on the four late factors and four earlier factors. This leaves averages of

    ∑ξ a_ξ ∫ β |L_ξ|⁴ |E_ξ|⁴,

with L_ξ from one late pair and E_ξ from one earlier group. A distinct-row earlier group uses a product characteristic. These characteristics are real by symmetry. Both now depend only on T₁ readings, with F for E_ξ. The images in β depend only on setup and the fixed data. Drop L1 passage on the nonnegative expression.

Use the bins of dyadic.py, setting j=max(0,416−min valuation(ξ)) as in [blocklow](blocklow.md) over the 2k frequencies with valuation label 512 on zero. The bin starts at the largest v≤j. Set Pₘ(v)=2^(−cost(m,v)), an upper tail for a sum of m masks. On independent 32-bit grids for the two late products, orthogonality on each cell forces this mask sum to have valuation at least j. Thus for m=4,6,8,10,12,

    E_grid |L_ξ|^m ≤ Pₘ(v).

For a bin v let Hᵢ(v) be the i-th moment of the sum of the translated tests 2D−9632 on k independent dyadic subgroup cells from the table in dyadic. Let Jᵢ(v) be 2⁻ⁱ times the same moment on 2k cells. Define

    Aᵢ(w) = Hᵢ(w) for even i,  sqrt(Hᵢ₋₁(w) Hᵢ₊₁(w)) for odd i,
    Fᵢ(v) = min(Jᵢ(v), 2 ∑w P₄(w) min(Jᵢ(v), Aᵢ(w)/2)).

Then

    ∑_{ξ in bin v} a_ξ E |E_ξ|⁴ ≤ ρ²⁰⁴⁸ Fᵢ(v).               (2)

Indeed enlarge the bin to the annihilator of that product subgroup, which contains the bin by the valuation table. This only adds nonnegative terms. Equivalently add the independent subgroup variables to the earlier response. Expand fourth powers using four independent masks, with one sum for both sides or independent sums on them. At fixed mask sums and earlier readings, the translated moment averaged over the added variables is at most Jᵢ(v) by Fourier positivity, discarding shifts. For the second bound use |(x+y)/2|ⁱ≤(|x|ⁱ+|y|ⁱ)/2 on the two sides. Each now needs only one uniform earlier product. Transfer its nonnegative test to a 32-bit grid at cost ρ²⁰⁴⁸. If its mask sum falls in bin w, the grid image contains the dyadic subgroups for w. For even moments discard shifts by Fourier positivity. For odd absolute moments use Cauchy on adjacent even moments. This yields Aᵢ(w) per side before division by two. Take the minimum at fixed mask sums and use min(a,b+c)≤min(a,b)+min(a,c), then average each side separately. This proves (2) even with dependent earlier readings.

Apply Hölder jointly over modes in a bin and setup, with measure weighted by a_ξ |E_ξ|⁴ and conjugate exponents m/4 and q=m/(m−4). For the late factor the threeanchors comparison gives

    ∑ a_ξ ∫ |E_ξ|⁴ |L_ξ|^m ≤ ρ⁶¹⁴⁴ Fᵢ(v) Pₘ(v)

by (2), using ρ⁴⁰⁹⁶ for the two late grids. For the other factor, (1) with g=|E_ξ|⁴ and (2) give

    ∑ a_ξ ∫ |E_ξ|⁴ β^q ≤ ρ²⁰⁴⁸ Fᵢ(v) B_c(q)^q.

Use the pointwise bound at m=4. Dropping the late factor also gives q=1. Since ρ⁶¹⁴⁴<1.001 we obtain

    ∫₁ β Jⁱ ≤ Mᵢ = 1.001 ∑ᵥ Fᵢ(v) min(B_c(1), minₘ Pₘ(v)^(4/m) B_c(q)).

Use M₀=B_c(1) directly. The two required setup comparisons are separate throughout.

## Caps and the exponential

Use one common good submeasure G by further excluding the following events.

* For every k-subset of one class bound J by Cₖ with C=(9101,13803,18251,22393). The untilted 4+4 moments from tiltedsource give costs at most 2^(−bₖ) per set with b=(157,161,165,168). The checker verifies the even Markov inequalities at Cₖ+1.
* For dⱼ of one and two bound Iⱼ by 11000 and 18450 respectively. Each tile uses distinct bands, so heldbands applies jointly. On the independent plane model above bound the mass by (ρ¹²⁸ E s^W)^dⱼ / s^cap using s=1.038 and 1.025 respectively. This costs at most 2⁻¹⁵⁷ per column. Consequently Vⱼ≤9632+9101+cap+(10−2−dⱼ)5170+3750≤72000 if Rⱼ≤3750.
* Charge the common angular exception of rotationgain at .00049 · 2⁻¹³⁶.

Including the preceding rank exclusions, the deficit is bounded by

    z = 2⁻¹⁶⁸ + 2⁻¹⁴⁹⁰ + 512·2⁻¹⁵⁷ + .00049 · 2⁻¹³⁶
        + ∑g ∑ₖ binom(|g|,k) 2^(−bₖ).

A submeasure can be represented by an event using an auxiliary uniform variable. No indicator of the extra exclusions enters the signed moment estimate.

Let t=log r, P_d(x)=∑_{i=0}^d xⁱ/i!. For k=1,…,4 respectively take

    (d,s) = (84,6960), (124,12720), (90,12000), (72,12208).

The even Taylor polynomial is positive on the whole line and bounds the exponential on negative inputs. The ratio exp(x)/P_d(x) is increasing for x≥0 by differentiation. Therefore

    1{J≤Cₖ} r^J ≤ r^s P_d(tJ)/P_d(ts) + (r^min(J,Cₖ)−r^s)₊.

Multiply by β, drop passage at L2 and the extra exclusions on the nonnegative right, and use the signed moments above for the first term. For the second use blocks of integers [l,u] of length at most 16 starting at s+1 and ending at Cₖ. Each costs (r^u−r^(l−1)) min_{even i} Mᵢ/lⁱ by Markov. The resulting upper bound on

    E_fresh [1_S 1_G β r^J]

is denoted by Z(k,c), computed by estimate in [coupled.py](coupled.py). This argument uses the common caps only to truncate the exponential. It makes no signed comparison after imposing the caps.

## From the angular prices to a residual test

Let xⱼ=max(.36,Pⱼ/uₙ), f=.36²⁷ and H=1024. Compute Cₙ′ as an upper bound on

    (Pⱼ/uₙ)²⁷ r^[b+(n−2−σⱼ)a+H−Vⱼ]

over active columns at the smallest energy in each table bin, including saturation. The structural prices use σ=1 and have smaller maxima than the ordinary prices. The base-two logarithms for types 9 and 10 are approximately −50.297 and −49.459. Thus for an active k-subset A,

    ∏ⱼ∈A xⱼ²⁷ ≤ (∏ⱼ∈A Cₙ′) r^[k(hₖ−H)] r^[∑ⱼ∈A (Rⱼ−hₖ)] β r^J.    (3)

Every inactive column costs f exactly.

By the rotation sum on G, p₃<1/40 implies ∑Pⱼ>499.2=∑uₙ. Some class has mean x at least one with weights qⱼ=uₙ/∑_{i∈g} uₙᵢ. In each class take the ordered, distinct four-draw sum with terms ∏ qⱼ xⱼ²⁷. On this bad event one of these sums exceeds .31.

Here are details of the lower bound. Each weight lies in [.006,.024]. Put δ=.024 and wₖ=1−(4−k)δ. With k draws left, remaining mass at least wₖ and current normalized mean at least m∈[0,1], the remaining ordered sum using original weights is at least Fₖ m^(27k). Take F₀=1 and

    h = δ/(wₖ−δ),    Fₖ = wₖ Fₖ₋₁ (1−h/4)^[27(k−1)].

For m>0, if every x<1.25m, deleting any element leaves mean at least m(1−h/4). Use induction then Jensen on the first draw. Otherwise retain one element with y=x/m≥1.25. Its deletion leaves mean at least m max(.36,1−h(y−1)). The product y max(.36,1−h(y−1))^(k−1) has minimum at 1.25 or 1+.64/h by log concavity up to the transition and monotonicity thereafter. Its 27th power times .006 exceeds one, sufficient for the same induction. The case m=0 is immediate. The checker verifies the endpoints and F₄>.31.

Multiply each sample term by r^(−Dₕ) and apply (3) to its active subset. The residual factor cancels or decreases. Drop the activity indicators on the resulting nonnegative terms. Sum the remaining inactive weights with bound one per draw, allowing repeats in that part of the upper bound. Define T₀′=5f⁴ and

    Tₖ′ = binom(4,k) f^(4−k) ∑g ∑_{ordered distinct j₁,…,jₖ in g}
                Z(k,c) ∏_{j∈A} qⱼ Cₙ′.

The checker groups terms by counts of selected columns in each tile, charging k! orders and checking the number of terms. The five log₂ values are approximately −156.863, −160.442, −160.174, −156.835 and −150.270. Their sum before taking logs is below 2⁻¹⁵⁰. Charge the complement of G by its mass alone. The claimed bounds follow from

    z + (T₀′ + ∑ₖ₌₁⁴ r^[k(hₖ−H)] Tₖ′) / .31

which gives less than .01181 and .49069 respectively in units of 2⁻¹³⁶.

## What remains

For example a sufficient untilted target at hₖ=1024 would be

    E_fresh [1_S 1_G β r^J r^[∑ⱼ∈A (Rⱼ−1024)]] ≤ 3000 Z(k,c)

for every k-subset of a class. Then (3) without the tilt costs at most z+3000 ∑ Tₖ′/.31 < .603 · 2⁻¹³⁶. A corresponding weighted sum would suffice as well. This would leave room under the .992 budget of [Stock.fresh_exceptional](../DrawLaw.lean). The residual comparison is unproved. Accounting for other source patterns, including when four earlier groups are unavailable, is a separate obligation.

## Replay

With this directory and the original dependencies on PYTHONPATH, run python3 -BP heldbands.py and python3 -BP coupled.py after the checks of tiltedsource and rotationgain. The latter uses integer ceilings for roots, rational upper and lower bounds for powers and the alternating series for log r. Floating-point arithmetic selects an even order in the layer bound and prints diagnostics. Every selected order yields a valid bound checked with integer arithmetic. These are numerical checks of a written probability argument.
