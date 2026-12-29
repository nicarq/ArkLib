# Pricing all four-site terms by frequency averaging

This replaces the last integration of lowerprofile.md. Use the earlier subprobability, assumptions and exclusions there, including the pre-L2 tests of biasprice.md and the two ceilings on the lag energy and occupancy at grade 100. Additionally discard at most 1.01 exp(−106) on the selected law before amplifying the bounded event. Run python3 -B fourprofile.py after the earlier checks.

With v=.0058, t=v/.248, the term v(J−192) of radial.md can be priced as follows. Use any one row of the table.

| Total Hölder weight | Total log charge |
|---:|---:|
| .385 | 1.988 |
| .390 | 1.522 |
| .395 | 1.113 |
| .400 | 1.096 |
| .405 | 1.095 |
| .415 | 1.094 |

The only retained part of this term is

    v(J−J_ZZ+2t(A+F)),

placed with the other terms of radial.md at the remaining weight. There is no retained r, no W and no additional unpriced mask test from jointquad.md. For example the .400 row meets tierprice.md if the combined remaining exponent divided by .60 has log moment at most (10.70−1.096)/.60. This is still a sufficient condition. The remaining moment, pre-L2 tests, earlier donor and other comparison hypotheses need their own proofs.

## The three additional sign estimates

At four distinct sites, use Q(h), L(h) of relax.md and retain Q(1)≥400 and |gᵢⱼ|≤.42 min(nᵢ,nⱼ). Here the argument 1 means four unit magnitudes, with the same individual signs as h. For three further tuples require the following lower bounds uniformly over their permutations and signs.

| h | Q(h) at least | Finner parameter x |
|---|---:|---:|
| 1112 | 700 | .73 |
| 1122 | 1000 | .51 |
| 1222 | 1300 | .37 |

Use the same prospective calculation as finnermask.md with density .36. The sum of the magnitudes is at most seven, so no cap applies and the weighted pre-packing cost is Q(h). The checker verifies a probability bound exp(−129) per tuple and assignment, using the given x. There are at most 3·8·128⁴ assignments, giving the additional exclusion above after L2 selection.

For every ordered positive h of total at most nine put D_h=400 except for those three types, where it is the table threshold minus L(h). We have 400≤D_h≤1137 and

    Q(h) ≥ L(h)+max(D_h,Q(1)).

Put N=∑ nᵢ over these four sites and S=2∑_{i<j} εᵢ εⱼ gᵢⱼ. Thus Q(1)=N+S and N≥1856. Define

    c_h=max(.149, G^(D_h−400) [1456/(1856−D_h)]⁴).

Then

    G^Q(h) ≤ G^L(h) [G^1637 + G^400 c_h S⁴/(N−400)⁴].

Indeed put x=−S/(N−400). At x≤.15 the first term suffices since N+S≥400+.85·1456. On [.15,.38] use G^(N+S−400)≤G^(1456(1−x))≤G^1237+.149x⁴. The second inequality is checked on intervals of length .001, taking opposite endpoints and rounding the left exponent down. On [.38,x₀], x₀=(N−D_h)/(N−400)>.38, the function G^(N−x(N−400)−400)/x⁴ has convex logarithm. At .38 it is ≤.149 by the checker. At x₀ it is at most c_h since (N−400)/(N−D_h) decreases with N. Above x₀ the cap G^(D_h−400) divided by x⁴ decreases. This proves the bound.

As in relax.md, the sum over ordered h of G^L(h) times the four spectrum(1) amplitudes is below 2000. With the factor c_h the sum is below 1200. For a fixed ordered list of four distinct sites the small harmonics in the conditional expectation of the product of their four U digits thus have total absolute bound

    2000 G^1637 + 1200 G^400 E_ε S⁴/(N−400)⁴.

The expectation here refers to enumeration of Fourier signs, since each positive residue magnitude has equal total amplitudes on both signs. It makes no independence assertion about the selected masks. For the six edges of the four sites,

    E_ε S⁴ ≤ 16·28 ∑_{i<j} gᵢⱼ⁴.

Indeed in the fourth power before the factor 16 only a single edge four times, two doubled edges, or the four edges of one cycle give even degrees. There are 6+6·15+24·3=168 ordered terms. Bound each by the average of the fourth powers of its four factors. Symmetry gives coefficient 168/6 on each edge.

## Averaging over the output frequencies

At any fixed donor position consider the conditional fourth moment of the unnormalized packed evaluation of U. Only the part with four distinct logical sites and positive residue sum ≤9 needs a new estimate. Expand this part directly in the complex evaluation, two direct and two conjugated factors, and average over the 64 representative frequencies. This agrees with the average over all 128 odd roots, since the four-site contribution is real and invariant under conjugation by interchanging the factors. The separated low-harmonic sum at fixed sites is real by pairing the frequencies with their negatives. For all other parts one can still use the estimates for the real projections and the factor 8/3 from jointquad.md. In fact averaging a real projection fourth power over direction gives 3/8 times the complex fourth power, also coefficientwise for the polynomial in the logical entries. The splitting of the conditional moment is invariant under permutations of the factors.

A tap is a nonzero incidence between a logical index i and a physical address in the packing matrix P, of sign ±1. Every i touches δᵢ addresses. Each address touches one or two logical sites, and all its incident indices have δᵢ equal to this same count. These facts follow from Stock.pack. There are 224 taps. In the root average a tuple of four taps at physical addresses a,b,c,d survives only if a+b−c−d=0 modulo 128, and the remaining multiplier has absolute value one. The congruence fixes the last address given the first three. Thus at most 2·224³ choices survive for the constant term.

Use the grade ceilings V,m of lowerprofile.md and put n=682−m, α=341/(4m),

    Z=(1−α)/582² + α/(n−100)²,
    B=128 [3.25·1.75² V + 4·.1875(V+341²)].

We bound the sum of gᵢⱼ⁴/(N−400)⁴ over surviving tap tuples for any fixed edge of the list. With dᵢ=nᵢ−100 the denominator is at least 256 times the product of the four dᵢ by arithmetic-geometric mean. On the edge,

    gᵢⱼ²/(dᵢ dⱼ) ≤ (.42 n/(n−100))².

Fix its two taps. For the other two, the address congruence is a permutation between their physical addresses. Thus, summing the products of their 1/d weights costs at most the sum over physical addresses of the squared total incident weight, by Cauchy. This is at most ∑ᵢ δᵢ²/dᵢ² by Cauchy at each address and the incidence counts above. The latter is ≤416 Z by the chord bound and the period-four weighting of the singleton count in lowerprofile.md. For an upper bound after these reductions, drop the other distinctness restrictions.

Finally ∑_{i≠j} δᵢδⱼ gᵢⱼ²≤B. Indeed replace δᵢδⱼ by the average of their squares and use symmetry. Expand g=1.75 A+S in the notation of lowerprofile.md. The cross term vanishes by its lag identity with period-four weights δᵢ². Use ∑ δᵢ²=416, the common off-diagonal squared length bound V of A, and max δᵢ²=4 on the centered contribution. This proves the claim.

Consequently the contribution to the complex fourth moment averaged over the representatives is at most (8/3)·2000 r₀ with

    r₀=ceil((3/8) [2·224³ G^1637
             + (3/5) G^400 (16·168/256) (.42 n/(n−100))² B·416 Z]).

The factor 3/5 is 1200/2000 and 168 accounts for 28 times six edges. Use the upward-rounded value from bound(). This calculation depends only on the lag and occupancy grade, without any test on the four-site cycle sum.

## Using an averaged fourth bound in the variance estimate

Compute p,q,z at each grade by lowerprofile.md. Write u(r) for the formula for U₄ in relax.md before the minimum. We now have the conditional bound u(r₀) on the **mean over f** of E|Û_f|⁴. The upper and lower second moments and the mixed fourth bound Uₘ still hold individually. Here are the required changes to W₁ in relax.md.

Let T=L₄+u(r₀)+2Uₘ and set Vₛ=22·224+V₊+2.4·224. In the low and middle argument of jointquad.md the bound T on E A_f² now holds on average over f. Subtract the same individual lower bound on the squared mean for the matching entries except at the two row boundaries. For a quartet permutation f↦g the average of E A_f A_g is at most T by Cauchy, also for the two rows at a boundary by the same orthogonal-sum argument as in jointquad.md. Thus each of the variance bounds denoted by x in L(x) of relax.md now holds on average, with x≤T. To add the fixed shift M, replace L(x) there by

    64x + 4·480√(x Vₛ) + 4·3584 Vₛ.

Indeed use Cauchy on the cross term over f since ∑ |M̂_f|²=3584 and √(64·3584)≤480. Define

    d=4(480−136)√(T Vₛ)/64,
    k=r₀+ceil(3d/16000).

Then u(k)≥u(r₀)+d since the slope is 16000/3. Hence the original L applied with u(k) in place of u(r₀) covers the new expression, simply by the increase of its linear term alone. The checker verifies no cap 855⁴ is encountered at k.

The high argument uses the averaged fourth bound directly by Minkowski over the joint space of frequencies and donor digits for the pure quartic part. For the linear part a bound uniform in the position at each frequency is needed. For the rounding term its individual second moment square root is at most

    (√(22·224)+16√V₊)/256 ≤ (L₄^(1/4)+16 u(k)^(1/4))/256

as u(k)≥V₊² is checked. The raw centered donor second moment at a given frequency is independent of position by the common conditional donor grid. Thus the same high calculation applies with u(k). No other steps need an individual fourth bound. We may therefore use W(p,q,k,z) from relax.md throughout this grade.

## Paying the grade

Use the first satisfied grade as in lowerprofile.md. For each grade x let W_x be the preceding numerical value and let m_x equal one for the first grade and 2 exp(−x_prev) otherwise. On the selected law the mass of the grade is at most 1.01 m_x by the same comparison. Use this grade price in place of the term W in relax.md and allocate a further Hölder weight b to its moment. At total weight .35+b the log price is at most

    .214 + b log(1.01 ∑_x m_x exp(v W_x/b)).

The checker compares the inner sum directly to the appropriate exponential by rational enclosures. This calculation replaces the additional .04 weight and the residual R(r) of lowerprofile.md together. The comparison to the first selected L2 mask occurs before any subsequent indicators are dropped. The result needs no independence between that selection, the opening, and the other retained statistics.
