# A single residual test after charging 118 image products

This removes the 36 exterior products of X₂ rows 23 through 28 in addition to the 82 of [coupled](coupled.md). The threshold uses the count of remaining planes. There is no penalty for the number of repeated bands in a tested set. The partition of tested sets changes. The result uses the same five-class 4+4 source hypothesis as coupled, for each fixed request and ordinary query with arbitrary native rank. It changes no step of the protocol. The remaining tail and the cases without these sources are open.

## Actual output test

Use the same [fresh law](outputlaw.md), passing root proposal, S, p₃, Vⱼ, nⱼ, Lⱼ, σⱼ, Pⱼ, u, x, r=1.00435 and a=5170 as in coupled. Keep the same pre-setup choices and the same meaning of active for pricing. Extend B there to

    B = {160,…,229} ∪ {124,…,129} ∪ {134,…,139}
        ∪ {i : 230≤i<290 and i mod 10≥4}.

Use the new B for the actual plane occurrences in each column,

    Bⱼ = {i∈B : (30+i) mod 64 = floor(j/8)},     dⱼ = |Bⱼ|,
    Iⱼ = ∑_{i∈Bⱼ} e[3312+8i+(j mod 8)],
    Rⱼ = Vⱼ − Lⱼ − Iⱼ − (nⱼ−2−dⱼ)a.

Thus R is determined by the middle and high responses at their physical addresses, the opening, the other 182 products and the binary allowance. In particular it does not need any of the readings subtracted in its definition.

Use the 25 classes of p=171j mod 512 specified by PARTS in [bandclasses.py](bandclasses.py). Each line of PARTS is one class given as a union of half-open intervals. As in coupled let Dₕ be the maximum of 0 and

    ∑ⱼ∈A (Rⱼ−hₖ)

over subsets A of k=1,…,4 active columns of one class. Let D₁ be the maximum for k=1 alone including zero. These bounds include the full exceptional cost, in units of 2⁻¹³⁶.

| h | E_fresh [1_S 1{p₃<1/40} r^(−Dₕ−3D₁)] |
|---|---:|
| 1024, 1024, 1024, 1024 | < .015 |
| 2400, 1600, 1400, 1280 | < .33 |

Taking **all** subsets instead of active subsets gives the same bounds with Dₕ and D₁ computed from just the residual. In either case these are also bounds on the ordinary bad-admission mass where Dₕ=0. A sufficient task on the 4+4 branch is to bound the remaining bad-admission mass where Dₕ>0. The same indicators and weights can be used when averaging over root proposals, with no passage probability in the denominator.

## The 25 classes

Each new class lies in one of the five previous classes. The [source comparisons](tiltedsource.md) and paired low caps therefore apply with no extra cost. Separate products into early raw rows 16 through 22, late raw rows 23 through 28, and opening rows 12 and 13. The partition has the following properties for the products used by any one class.

* The opening products have at most one row per band and use only exterior bands.
* With a late row present there is only one such row across all bands. The early raw products have at most one row per band.
* With no late row present there are at most two early raw rows per band.

These are geometry checks and require no observations of the setup. The last row of raw products causes special care because its tiles wrap onto two early raw rows. The partition separates columns that would cause simultaneous collisions there.

## The image and low moments

Intersect [heldbands](heldbands.md), [mixedsix](mixedsix.md) and the paired threeanchors comparison of coupled on a common submeasure. For a k-subset A in a class let o count its opening plane occurrences and m its raw plane occurrences, counting different columns of the same product separately. Write

    β = ∏ⱼ∈A r^[Iⱼ−a(dⱼ−σⱼ)],    J = ∑ⱼ∈A (Lⱼ−9632).

The image comparison (1) of coupled now holds with

    B(q) = M(q)^o M(2q)^m.

To see this, form two lists of raw products. When there is a late row use the early list and the late list. Otherwise assign at most one early product per band to each list. Keep the same opening products and the same two earlier T₁ readings F on both lists. On the early lists use heldbands. On the late list use mixedsix, dropping the unneeded opening products. The retained openings have mutually independent uniform field laws for the nonzero multipliers, independent of F, since their exterior bands are distinct and F uses the prefix. Thus on each comparison the required nonstructural images are independent of F with independent uniform grids. A structural image stays zero.

Apply Cauchy to β^q g(F) with the raw exponents doubled on each separate list and the opening exponents and g unchanged. This gives B(q) by the grid computation of coupled. For infinite q use the same pointwise bound. No joint law of the two lists is needed. This argument still works when a list is empty.

Consequently the whole signed-moment and exponential estimate in coupled applies with count vector (o,m,0,0), giving

    E_fresh [1_S 1_G β r^J] ≤ Z(k,(o,m,0,0)).

Here G uses the same paired caps and angular exception, and replaces the image cap by the following one. As before the extra cap and angular indicators are imposed only on nonnegative tests.

## Caps for the larger classes of images

For dⱼ−σⱼ equal to 0,1,2,3 respectively impose

    Iⱼ ≤ C[dⱼ−σⱼ],    C = (0,11000,22000,28300).

Each costs at most 2⁻¹⁵⁷ on the rank submeasure. Write M₀(s)=ρ¹²⁸ E s^W for the plane W of coupled. For one plane use M₀(1.038) and Markov. For two, apply Cauchy at base √1.038, giving the same bound at twice the threshold. Further structural zeros only reduce these costs.

In the three-plane case call the designated first product X. Besides X there is a late product Y and either an opening product or another early product Z. Both Y,Z are exterior with different bands. The pair X,Z has the heldbands comparison. The pair Y,Z has the mixedsix comparison, retaining the exterior opening when Z is such a product. Cauchy on the two pairs, with exponents doubled on X and Y and unchanged on Z, gives at s=1.016

    E s^Iⱼ ≤ M₀(s²) M₀(s).

This yields the third threshold. In particular on G, for active j,

    Vⱼ ≤ v(nⱼ,σⱼ) + D₁,
    v(n,σ) = max_d [9632 + 9101 + C[d−σ] + (n−2−d)a + 2400].

The maximum uses d=1,…,3 for n=9 and d=1,2 for n=10. Together the rank tests, paired low caps, these image caps and the angular estimate cost at most the deficit z in coupled plus 2⁻¹⁴⁷.

## Sampling inside smaller classes

Give a member of a class g weight qⱼ=uₙ/∑_{i∈g} uₙᵢ. Let S_g be the ordered distinct four-draw sum with terms ∏ qⱼ xⱼ²⁷. On the bad event and G some class has weighted mean x at least one by the same rotation sum. For that class we show

    S_g ≥ F_g r^(−3D₁).

Here F_g is computed by lower in the checker. Write δ for the maximum member weight, wₖ=1−(4−k)δ, t=1.15. The induction is the one from coupled. At k≤3 draws left and remaining mean at least m∈[0,1], require the ordered sum to be at least m^(27k) times the product of the first k factors below. At k=4 require only m=1 and allow the extra r^(−3D₁).

If all x<t m, the factor is

    wₖ (1−.15δ/(wₖ−δ))^[27(k−1)]

by Jensen and the mean left after deletion. Otherwise use one location with y=x/m≥t and weight q. The remaining mean is at least m max(.36,1−q(y−1)/(wₖ−q)). This gives a factor

    q [y max(.36,1−q(y−1)/(wₖ−q))^(k−1)]²⁷.

For k≤3 minimize at t and 1+.64(wₖ−q)/q by log concavity and then monotonicity. The case m=0 is immediate. For k=4 use y=x and multiply the displayed factor by r^(3D₁). At table bin endpoint V with y≥t, use the lower bound max(0,V−49−v(n,σ)) for D₁ from the caps. The checker takes the minimum at these discrete prices including the saturating bin for each type and possible weight. For each k take the minimum over both cases and all weights in g. F_g is their product.

Thus on G,

    1{p₃<1/40} r^(−Dₕ−3D₁) ≤ ∑g r^(−Dₕ) S_g / F_g.

This is why the extra tilt uses just a singleton excess. On Dₕ=0 that cost disappears.

## Summing and replaying the calculation

Use (3) of coupled with this B and the new R. As there the factor r^(−Dₕ) pays the residual in every active set, the inactive draws cost at most f=.36²⁷ each and their remaining weights sum to at most one per draw. For a column with oⱼ opening and mⱼ raw occurrences, form the product in formal variables s,x,y

    ∏_{j∈g} (1 + s qⱼ Cₙ′ x^oⱼ y^mⱼ).

The coefficient of s^k x^o y^m counts the weighted distinct sets. Multiply by

    binom(4,k) k! f^(4−k) Z(k,(o,m,0,0)) / F_g

and sum over classes and o,m to give Tₖ. Take Z=1 for k=0. The checker obtains log₂ values approximately −151.777, −149.363, −146.675, −146.206 and −146.282. The final bound is

    z + 2⁻¹⁴⁷ + T₀ + ∑ₖ₌₁⁴ r^[k(hₖ−1024)] Tₖ.

In the stated units the results are below .01450 and .32191. A sufficient target for the ordinary bad-admission mass is the following local estimate for each nonempty subset used here. Put d(A)=max(0,max_{j∈A}(Rⱼ−2400)) and d(∅)=0.

    E_fresh [1_S 1_G β r^J r^[∑ⱼ∈A(Rⱼ−1024) + 3d(A)]] ≤ 250 Z(k,(o,m,0,0)).

Indeed in S_g multiply each ordered term by r^[3d(A)] for its active subset A. The resulting sum on the chosen class is at least F_g. The extra factor was needed only when selecting an initial y≥1.15. Every term used in that lower bound contains the selected active column. Its own singleton excess suffices in the table comparison. Now apply (3) of coupled to the modified sum without the tilt. The resulting bound, including the common deficit, is below .65 · 2⁻¹³⁶. This residual estimate remains open.

Run python3 -BP bandclasses.py with this directory and the original dependencies on PYTHONPATH after the coupled and mixedsix checks. All printed decimal values are for orientation. The numerical inequalities are checked with integer or rational bounds. The probability argument is written mathematics.
