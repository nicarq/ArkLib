# Integrating the shared endpoint before the short product

**Retired for unrestricted L3.** The [block 315 lower bound](productfloor.md) applies to the prepoint price as well as the realized short products.

For the K=12, r=1.0025, (C₉,C₁₀)=(51000,56300), b=148 line of [shortproduct](shortproduct.md), the opening can be replaced by a prepoint center while retaining the same test-set law, rate and degree. No restriction on individual column energies, active packets, source counts or setup rank is required. This is a conditional estimate of the bad event. It does not assert the analogous bound for the opening moment on every fixed subset.

## Remaining integral

Use the fresh law, structural flags, weights d₉=256, d₁₀=40, random subset A, binary allowance, and decomposition Vⱼ=Zⱼ(ξ)+Oⱼ(u)+Tⱼ of shortproduct. Put bⱼ=0 at j≥240. For opening columns j=8z+d compute bⱼ from X₂. The following choices use the bank definitions, fixed eight triples, four consecutive blocks and prepoint Jacobian tests of [fourendpoint](fourendpoint.md). A pair of coprime minors must refer to the same output group. Select one route per whole row before the point, using the center on each of its eight planes.

| Row or certificate | bⱼ |
|---|---:|
| Any of the 13 raw rows z=16,…,28 | 6000 |
| Nonraw, two coprime six-axis minors for each of the eight triples | 6000 |
| Nonraw, two coprime eight-axis minors per consecutive block as in [open8](open8.md) | 6250 |
| Nonraw, cover by pairs of banks with two coprime four-axis minors on each pair | 6900 |
| Any nonraw row without further tests | 10800 |
| Any row with deterministic componentwise bounds on Oⱼ | Those bounds, including 0 on a zero row |

For the pair route take nonnegative weights λ_T on pairs with ∑_{T containing t} λ_T/2=wₜ/28 for each bank t as in fourendpoint. Four groups of four banks of equal weight, one group of weight one and the other three of weight two, can each be partitioned into pairs for this purpose. On a deterministic route use bounds in [0,14336]. The price 10800 ensures the argument is available at every prefix. These numbers are centers in an integral. Opening energies can exceed them.

It suffices to prove

    ∫₂ E_A [1{|A|≤12} B(A) r^[∑_{j∈A}(Tⱼ+bⱼ+4816σⱼ−Cₙⱼ)]]
        ≤ .99053 · 2¹²,                                                (1)

where B(A)=E_ξ[1{L2 pass} r^(∑_{j∈A}Zⱼ(ξ))] and ∫₂ retains the first two fresh passes as in shortproduct. Use the actual cyclic response addresses of [columns](../columns.md) and the shared original masks. There are no repeated positions in A. Inequality (1) fails for the fixed request above. In particular the distribution of T, B and the centers can be dependent. No claim is made that the cheaper nonraw certificates hold at all inputs. This removes the realized endpoint and its conditional product moment without proving [Stock.TierEstimates.third](../TierBudget.lean) or modifying Akita.

## A scale known before the point

Work at [Stock.beforeOpening](../EndpointLaw.lean), with the L2 passage indicator included. The point still consists of ten independent uniform arguments in K of order Q=q⁴, q=2³²−99. Write

    Yⱼ = Vⱼ−Oⱼ+4816σⱼ,    ℓₙ(y) = log_r(1+r^y/dₙ),
    L = min_{s≥0} (12s + ∑ⱼ ℓₙⱼ(Yⱼ+bⱼ−Cₙⱼ−s)),
    D = (1+1/256)^432 (1+1/40)^80,       G=43662.

All these values are known before the point, including a minimizing s by continuity and growth at infinity. The checker gives rᴳ≥16·2¹⁴⁸ D. By (2) of shortproduct with x=r^(−s),

    r^(L−G) ≤ 2⁻¹⁴⁸ E_A [1{|A|≤12} r^[∑_{j∈A}(Yⱼ+bⱼ−Cₙⱼ)]].            (2)

Hence L≥G already pays for conditional mass one. In the remaining case choose a minimizing s. Each nonnegative logarithm is less than G−12s, so

    Vⱼ+4816σⱼ ≤ Cₙⱼ+log_r dₙⱼ+G−11s+Oⱼ−bⱼ.

Here Oⱼ−bⱼ≤14336−6000, including on deterministic routes. Thus the left side is at most 106000 or 110600 according as n=9 or 10. This reduction costs no exceptional probability. It is important to apply it to the prepoint product rather than to an arbitrary subset.

For type n let (v,P) run over all price bins of [rotationgain](rotationgain.md), using the least energy plus 4816σ for v and the fixed structural flag on each table. Keep both tables and all bins with v at most the just-proved type bound. For an integer a≥0 form the increasing function

    mₙ(h) = max_{v,P} (aP − ℓₙ(v−h)).

Given an upper end H≥s use the inequalities

    aPⱼ ≤ ℓₙⱼ(Yⱼ+bⱼ−Cₙⱼ−s) + mₙⱼ(Cₙⱼ+H+Oⱼ−bⱼ).

Let U denote the simultaneous good event of the endpoint calculation below. If R bounds the conditional logarithm to base r of

    E_point [1_U r^[∑ⱼ mₙⱼ(Cₙⱼ+H+Oⱼ−bⱼ)]],                            (3)

then Markov gives

    Pr_point[U, ∑Pⱼ>499.2] ≤ r^[L−12s−499.2a+R].

It therefore suffices to check G+R−499.2a≤12s. Starting at H=⌈G/12⌉=3639 the checker chooses a and replaces H by

    max(0,⌈(G+R−499.2a)/12⌉).

The preceding inequality holds for every real s in the intervening interval. The checker verifies strict descent through zero. The choice of a uses H alone. In particular no per-subset independence or point-dependent choice of scale is needed.

## The row moments

Take U to include the complete [rawsix](rawsix.md) event, costing below 2⁻¹⁴⁶ in fresh prior mass. On every selected coprime route require at least one of the two minors per group nonzero at the point. This costs at most 17·16·65²/Q²<2⁻²³⁰ by the [coprime count](divisor.md), since every relevant group has total determinant degree at most 65. There is no requirement to use a coprime route on any particular row.

Apply Hölder to the thirty row factors in (3) with the indicator of U in every factor. Use order p=30 for each raw row, 42 for the other seven type-9 rows, and 25 for the ten type-10 rows. The reciprocals sum to one. The 272 nonopening terms contribute 272m₉(C₉+H). For each row z let R_z be an upper bound for

    log_r E_point [1_U r^[p ∑_{d=0}⁷ mₙ(Cₙ+H+O_{8z+d}−b_{8z+d})]].

Use R=272m₉(C₉+H)+∑_z R_z/p_z. For a deterministic route take the direct bound 8p mₙ(Cₙ+H).

For a constant center b let F be an increasing convex majorant of mₙ on [Cₙ+H−b,Cₙ+H−b+14336], as constructed below. Write h=Cₙ+H−b. The row test r^[p∑ F(h+O)] is increasing and convex in the vector of eight energies. Apply the weighted group Jensen argument of fourendpoint. For a logical output group with l axes, the regular comparison for one minor costs

    l! ρ^(4l) (E_grid r^[p F(h+W)])⁸,           ρ=2³²/q.                   (4)

Here W uses independent balanced digit squares with precisely the weights and allowance for l in the grid table of fourendpoint. In particular for l=6 it has 24 weights 28/3. For l=8 there are 8 weights four and 24 weights eight. For l=4 there are 16 weights fourteen. The power eight uses independent planes only on the extended word grid. The nonsingular comparison follows from the multiaffine root count, and charges each physical word once. For a coprime route sum two such bounds. On U any remaining joint vanishing is excluded.

For a raw row use (4) with l=6 on the locus of regularity of all eight triples at the point. For a zero row the deterministic route is also available. As in fourendpoint the singular probability is at most 8·49/Q on every prefix meeting the rank checks. On U the whole row is weakly majorized by the successive increments cᵢ of the rawsix caps. Thus add

    (8·49/Q) r^[p∑ᵢ F(h+cᵢ)].

On a prefix failing the required raw rank checks the contribution with U is zero. The singular bound uses no independent row assumption.

For the unconditional nonraw route use single banks and the affine-line argument of [critical](critical.md) and fourendpoint. A constant bank gives the vector 14336,224,0,0,0,0,0,0 as upper bounds. For a nonconstant bank use the larger of the two l=1 grid bounds in (4), with weights (56,56,56,56) or (28,56,56,56) and fixed allowance 28·64 in the second. Add the singular bound (9/Q) r^[8p F(h+14336)] from one nonzero derivative polynomial. The checker uses the maximum over the constant and grid bounds before adding this fee. Jensen is applied with a common center across all groups in the row.

## Convex majorants and replay

Use [shortendpoint.py](shortendpoint.py) after shortproduct, rawsix and fourendpoint. Run the `short_endpoint` section of [replay.py](../replay.py).

The checker encloses mₙ from above at multiples of 32 bracketing the interval. It uses lower bounds for ℓₙ in multiples of 1/64. Take the lower convex hull of these upper samples. Lift the entire resulting function by the greatest vertical gap to any sample and by the further amount

    (.0025)·32²/32.

At an interval between two sample arguments each smooth branch aP−ℓₙ(v−h) has second derivative at least −(log r)/4. It lies at most (log r)·32²/32 above the linear interpolation of its two endpoint values, by adding a quadratic of curvature (log r)/4. Since every hull kink is a sample argument, the stated lift dominates every branch and hence their maximum on the entire interval. The hull calculation checks nonnegative slopes. This proves the claimed majorant even when the maximizing bin switches in the interval.

Integer powers are rounded outwards at scale 2¹²⁸. The fractional base is an upper integer root enclosure for r^(1/64). A positive lower logarithm is used only after its upper power is checked against a lower argument. Positive exponential costs round the exponent upward and the power upward. The script verifies every integer upper logarithm by a lower power. Floating approximations merely choose candidates. The output displays H, a, the next H and numerical row bounds in route order, with deterministic first. These arithmetic checks accompany the written probability argument.

Finally (3) and the descending intervals prove the conditional price bound r^(L−G). Integrate (2) on the fresh passes, retaining the L2 admission indicator until forming B. Add the .00049 · 2⁻¹³⁶ rotation exception and the two losses for U once on the prior law. Condition (1) gives a total below .992 · 2⁻¹³⁶, sufficient by [Stock.fresh_exceptional](../DrawLaw.lean).
