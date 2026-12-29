# Two output tests for L3

> **Retired as an unrestricted proof route.** The [twelve-slot example](thirdfloor.md) exceeds the type-10 cutoffs on three columns simultaneously with mass above 2⁻¹¹⁰. Both tests fail there. The angular price bounds below still apply independently of those tests.

Fix any input and ordinary query before the shared setup. Use the original fresh law through three passes S of universal/outputlaw.md. Write Vⱼ for the physical column energy in universal/sixlimits.md, including the binary allowance. Type 9 means j≥80 and type 10 means j<80. At each tile z=⌊j/8⌋ choose the first i in [160,230) with (30+i) mod 64=z. Use the structural flag of universal/grouped.md for its source. This flag is fixed before setup. The result needs no observation of whether the product actually vanishes.

For all these requests, off one fresh exceptional mass below **.00049 · 2⁻¹³⁶**, either line below gives p₃≥1/40 on S. Use the same exception for both. A column exceeds its cutoff when Vⱼ is strictly greater than the entry. In each pair the second number applies to a structural zero.

| Test | Maximum Vⱼ over all 512 | Type 9 cutoffs | Type 10 cutoffs | Allowed exceedances | Upper bound on 1−p₃ |
|---|---:|---:|---:|---|---:|
| Mixed | 72,000 | 54,800 / 53,150 | 59,900 / 58,100 | Two in total | .974358160375 |
| Separate | 70,000 | 54,650 / 53,050 | 59,750 / 57,950 | Two per type | .96860108060546875 |

This removes both second-order counts and the separate spectral-failure counts in universal/sixlimits.md. The separate test weakens its remaining conditions. Its common maximum is higher than every old first cutoff. Each third cutoff is at least the old one. The mixed line has just **two** output events, a maximum and one count reaching three. It allows mixed triples to enter that count. The third-exceedance probability can be too large on the real law.

The disproved sufficient condition asked for the fresh mass of S on which neither line passes to be at most .99151 · 2⁻¹³⁶ for the third field by original/DrawLaw.lean. One may instead restrict to the active branch and use the .276 · 2⁻¹³⁶ no-source bound of inactive/spectraladmission.md, leaving .71551 · 2⁻¹³⁶ on the active branch. These allowances each use the new exception only once. No estimate of output energies on that complement is implicit.

## The checked implication on the physical witness

[TwoTailLaw.lean](../TwoTailLaw.lean) fixes the mixed test on the actual output of [BeforeOpening.output](../EndpointLaw.lean). For each j, [TwoTail.column](../TwoTailLaw.lean) sums cells 512r+j below 5712. These are the 3072 response cells, 240 opening cells and 2400 image cells in [Stock.foldParts](../StockFold.lean). It replaces the binary suffix by 224 on its 192 columns. [TwoTail.chosen_tile](../TwoTailLaw.lean) proves the selector formula 160+(z+2 mod 64), with the residue applied to z+2.

To use only the output, Lean takes the smaller cutoff whenever the eight cells of the chosen image vanish. This includes all structural zeros. For an accidental zero use the direct bound at the smaller cutoff. This convention only enlarges the event needing a tail estimate, and is always valid. The written comparison with the pre-setup structural flag also works and can give a smaller event.

[TwoTail.two_bound](../TwoTailLaw.lean) checks the 498871378112 total in billionths. [TwoTail.third_of_two](../TwoTailLaw.lean) assumes a bound on the mass where the explicit price sum fails to cover rejection, and one on the union of the two actual output events. The proof of the first assumption below is written mathematics with checked arithmetic. **The second assumption remains open.** [TwoTail.third_with_absence](../TwoTailLaw.lean) takes the separate no-source estimate as an additional hypothesis. [TwoTail.witness_count and TwoTail.tail_le](../TwoTailLaw.lean) allow a sum of singleton and unordered triple probabilities on the fresh submeasure. No independence of those columns is assumed.

## Prices and accounting

Use T from single.txt for nonstructural columns, in units of 10⁻⁹, with energy rounded up to a multiple of 50 and price 512 beyond the table. Structural columns use direct11.txt for type 9 and direct12.txt for type 10 by l3/rotation.md. Those unconditional prices are also available on all other columns. One may use the structural cutoff for an accidentally zero product too. The nonstructural estimate below includes accidental zeros in its comparison.

| Energy | T | Earlier pairprice |
|---:|---:|---:|
| 45,000 | .101549968 | .103895560 |
| 51,500 | .417045382 | .426482322 |
| 55,000 | .805680933 | .816628041 |
| 60,000 | 1.819000574 | 1.824431151 |

For the mixed test the two ordinary costs in billionths are 778520110 and 1794691217. Each covers its structural cutoff by the appropriate direct table. At 72,000 the larger direct cost is 10266216726. The sum is bounded by 430·778520110 + 80·1794691217 + 2·10266216726 = 498871378112. For the separate test take 430 ordinary type 9, 78 ordinary type 10 and two direct costs at 70,000 per type. This gives 495923753270. Divide by 512·10⁹ and apply the rotation union bound, with no independence between columns.

As a diagnostic only, in the independent packed-plane model of universal/orderprice.md with h=1024 the two mixed events cost less than 2⁻²¹⁷ and 2⁻¹⁴⁴ respectively. Use n planes at the ordinary cutoff or n−1 at the structural cutoff for type n. Take the larger tail qₙ. For triples sum binom(432,k) binom(80,3−k) q₉ᵏ q₁₀^(3−k) for k=0,…,3. This calculation does not transfer an independent-digit model to Akita.

## Removing the flat base charge

At every energy T ≤ max(C,U−.6), with C and U from universal/spectralbase.md. Retain that note's entire B computation and its original covered-tile rule. On every covered tile the chosen product is nonzero, so the corresponding row is nonstructural. On other tiles use U as before. Consequently the bound in that note holds with **B−21/640** in place of B. Indeed 21/640=28·.6/512 was added solely to cover spectral failures. The new exception replaces the .00755 allowance. This argument does not require monotonicity of a data-dependent choice of dual slopes. One may separately recompute the score with T and direct prices using the original valid dual construction.

With B≤.370 the squared response allowance becomes .6378125. For the 7+5 row of universal/pairedlow.md this permits R≤2158 in place of 2056. With the other rows in the same order the limits are 2125, 2053, 1944, 1800, 1610, 2087, 2053, 1944, 1823 and 1629. These follow by checking gap≥0 and gap²≥4dm with m=21200 R²/(512·10⁹), gap=.6378125−d−m. Alternatively keep the old R limits with B≤.4028125. The common costs are .00049 for this note, .004 for high and opening bounds and .0079 for the paired low estimate, leaving .97961 in units of 2⁻¹³⁶. The counts and remaining score and middle tails still need proof.

## Combining the scalar tails

Use M=1024, q=1−s/10000 for 100≤s≤430, θ=2πj/M and the signed transform zₐ=hₐ cos(aθ)+i gₐ sin(aθ) of l3/review.md with hₐ=(q⁻ᵃ+qᵃ)/2 and gₐ=(q⁻ᵃ−qᵃ)/2. For one scalar sum X, symmetry gives the two upper thresholds 496 and 529 in Stock.admits. For n=X−496 and [n] the least nonnegative residue take

    W(n) = (q^[n] + q³³ q^[n−33])/(1−qᴹ) + b 1{n≡−1 mod M},
    b = (1−q³³)/(1+q).

This is nonnegative and at least qⁿ times the sum of the two upper-tail indicators. Fourier inversion bounds the price by 65536 q⁴⁹⁶/M times the sum of the absolute transforms multiplied by the absolute kernel

    (1+(q exp(iθ))³³)/(1−q exp(iθ)) + b exp(−iθ).

This combines the tails before taking moduli and vanishes at θ=π. The transform modulus at a rotation is the product of the twelve individual mask transform moduli. Average those products over the 128 rotations. Conjugate frequencies have equal costs.

## A complex two-value interpolation at low frequencies

Fix an angle and tilt. The transform for one mask is the multiaffine polynomial R(v)=2⁻⁹⁸ ∑_S ∏_{i∈S}vᵢ on the actual support prefix. Choose a complex rational w near z₁₆, with w≠1. At each magnitude a put uₐ=(zₐ−1)/(w−1). Suppose on every vertex vᵢ∈{1,w},

    |R(v)| ≤ K₁ ∏_{i:vᵢ=w}(1+tᵢ).

Use slopes r,b,c,0 on sites 0–122, 123–125, 126, 127 respectively, from rates.txt in units of 10⁻¹². The symbol b here denotes a slope. The kernel coefficient above has no role in the vertex comparison. Multiaffinity and the triangle inequality bound the actual modulus by

    K₁ ∏ᵢ (|1−uₐ| + (1+tᵢ)|uₐ|).

The weights can be complex. In particular no order comparison on complex vertices is needed.

For a cylinder with k optional draws among n sites and x marked sites in that population, the optional numerator is

    A(n,k,x) = ∑ₗ binom(x,l) binom(n−x,k−l) wˡ.

Take the modulus after this sum. Forced marks multiply it by |w| for each. The dynamic program in complexprice.py takes maxima over all patterns of marks. In the colex recursion a cylinder with optional length n has previous length p. Mark x of its optional sites, use a bit h at n, and mark any d among the p−n−1 remaining sites. The maximum at total x+h+d receives the candidate

    |A(n,k,x)| + |w|ʰ · suffix(x).

This holds because the smaller cylinders all force n and never use the larger sites below p. The empty suffix has value zero. Apply this recursion from the last cylinder through the third, obtaining the bound on [0,122). In the second cylinder n=122, retain the bit at 122 separately from the count i in [0,123). The first cylinder has n=126 and x=i+j for j marks in [123,126). The bit at 126 affects only subsequent cylinders, and 127 is absent throughout. Thus division by 2⁹⁸(1+r)ⁱ(1+b)ʲ(1+c)^bit126 and maximization proves the vertex bound. All optional complex powers use exact integers with w on a 10⁻¹⁵ grid. rates.txt supplies proposed slopes only. Every use rechecks the required inequalities.

Let Lₐ(t) be the rounded upper logarithm of the interpolated factor at slope t. Let X be the sum of Lₐ(r)−Lₐ(t) over rotated sites and all twelve masks. Its upper bound m is twelve times the sum of the separate maximal differences with multiplicities 3,1,1 at b,c,0. For μ≤(1−exp(−m))/m and μ≥0, averaging exp(−X) costs at most 1−μ E X ≤exp(−μ E X). Every position visits each slope class with its prescribed multiplicity. The resulting product bound is K₁¹² exp(∑ Nₐ), with

    Nₐ = Lₐ(r) − μ(5 Lₐ(r)−3 Lₐ(b)−Lₐ(c)−Lₐ(0))/128.

The checker rounds Nₐ up and checks nonnegativity. For j<40 it can also use the complete-pair bound of l3/review.md or the low-frequency calculation of l3/pairprice.md. The latter has form K exp(T)(1−γT), so K exp((1−γ)T) suffices. These low-frequency comparisons have no image premise. Selection between certified bounds uses only the tilt and frequency.

## One grid plane at all upper frequencies

For one designated packed plane of energy V let F be its mask transform at a rotation. Write p=.246, r=p/(1−p), Hₐ=hₐ at q=.957 and

    s₀(q) = max_{a∈{1,…,16}} log(1+p(hₐ−1))/a²,
    D = H₁₆/(1+p(H₁₆−1)).

For each frequency 40≤j≤512, angular.txt bounds the rotational average of |F| exp(−s₀V) simultaneously for all tilts, outside one event of grid probability ≤2⁻¹⁶⁵ at that frequency. Units are 10⁻²⁴. The unconditional bound one follows by expanding the support average of ∏(1+(hₐ−1)) and using the colex inclusion count of l3/shape.md. Use this alone for j≥495 or whenever the moment estimate exceeds one.

To prove the moment estimate, use the 128th-root coefficient filter on each optional numerator ∏(1+zₐ u). Its degree n≤126 gives exact extraction at degree k. On the circle of radius r this bounds its normalized modulus by the angular average of the product of the optional factors

    Bₐ = |1+r zₐ exp(iφ)|/(1+r hₐ),   φ=2πi/128,

divided by binom(n,k) rᵏ/(1+r)ⁿ. Here normalization includes exp(−s₀V) for the full plane. Indeed each optional factor (1+r hₐ)/(1+r) fits the corresponding energy exponential. Each forced site costs at most D after normalization. Sites outside the cylinder cost at most one. For n<100 use D³¹ directly.

The factors Bₐ admit tilt-independent upper bounds. Set A=1−cos(aθ) cos φ and β=−sin(aθ) sin φ. The exact square is

    1 − [2r(hₐ A−gₐ β)+r² sin²(aθ)]/(1+r hₐ)².

For hₐ A−gₐ β use A if β≤0. Otherwise the universal lower bound is √(A²−β²)=|cos(aθ)−cos φ|, since A≥|β|. Write Gₐ=gₐ at q=.957. If β Hₐ≥A Gₐ, the minimum on the tilt interval extended to q=1 is at .957, giving Hₐ A−Gₐ β. This follows by differentiating A cosh x−β sinh x. In certgrid.py the endpoint test applies to the relaxed function with A rounded down and β up, using Hₐ rounded down and Gₐ up. The universal bound on the exact A,β remains available separately. Use Hₐ in the denominator. The resulting upper factors lie in [0,1].

Take the Lᵘ norm on the independent digit grid with u=8,12 or 16 chosen by frequency in certgrid.py. At fixed φ call l the norm of the single-site upper factor on |x|, b the norm of the product on (|x+y|,|x−y|), and d the larger norm on either member alone. Here x,y are independent uniform digits in [−8,7]. The full optional product would have norm l³² b⁴⁸ by Stock.pack. With m=128−n missing sites it has norm at most

    l³² b⁴⁸ max(1/l,d/b,1/√b)ᵐ.

A missing singleton, one missing member, or a wholly missing pair costs respectively 1/l, d/b, 1/b. Since m≤28, writing the maximum as a maximum of three monomials shows the expression is increasing separately in l,b,d. Upward-rounded roots are valid even in the denominator of this combined expression. The same bound works at every rotation because the physical pairs rotate together.

Apply the triangle inequality in Lᵘ to the angular average, the cylinder mixture with weights binom(n,k)/2⁹⁸ and the rotational average. Keep the small deterministic n<100 contribution separate. The resulting random upper bound uses no tilt. Multiply its norm by 2^(165/u), add the deterministic contribution, and use Markov. This proves the angular claim without counting rotations, angles or tilts in a union bound.

## Combining the estimates

Use the selected plane at one column of its eight-plane image. For any nonstructural selection, universal/grouped.md supplies the marginal grid comparison on a common good submeasure, also on the fresh submeasure of first passes. The other columns and rows need no conditional independence. On the grid the selected energy V exceeds L=10941 with probability at most 2⁻¹⁶⁰ by l3/tiles.py. With 512 selected planes, the total discarded mass is at most

    2⁻¹⁸⁰⁰⁰ + 1.001·512 (473·2⁻¹⁶⁵ + 2⁻¹⁶⁰)
    < .00049 · 2⁻¹³⁶.

At an upper frequency the remaining eleven rows at every rotation are bounded by exp(∑ Nₐ), where Nₐ=log(1+p(|zₐ|−1)₊) by the same inclusion count. The selected plane contributes the angular bound times exp(s₀V). At a low frequency use the twelve-row bound and charge the selected plane at the largest Nₐ/a². In either case write K for the multiplicative constant and b for the selected plane rate.

For a total energy cap E, weight each nonzero magnitude a in the remaining eleven rows by its share of their total energy. Jensen gives a weighted sum of

    K exp((E−L) Nₐ/a² + L max(b,Nₐ/a²)).

Indeed first increase the remaining energy to E−V and then raise V to L after increasing b to at least Nₐ/a². This last algebraic upper bound remains valid when E<L. If the eleven rows vanish, any weights suffice. The weights are common to all frequencies, so add the terms with their kernel factors before maximizing over a. Every function at a fixed tilt is convex and increasing in E. Use the endpoint chords, suffix minimum, Cauchy zero range and column cap of l3/table.py. The rational checks reuse l3/certificate.py at scale 10²⁴, the alternating logarithm upper polynomial of l3/colexratio.py and integer root ceilings, including a checked cube root for u=12.

## Reproduction

With the original directories on PYTHONPATH and this directory first, run these in order with assertions enabled.

    python3 -BP certgrid.py
    python3 -BP checkprice.py
    python3 -BP implications.py

These check angular.txt, single.txt and the stated budgets and comparisons. The first two programs accept --emit for regeneration. This is a written probability argument with arithmetic checks. The two output probabilities and the remaining pre-mask and middle tails have no unconditional bound here.
