# Honest L3 exhaustion on dispersed native supports

This is a written argument with rational checks, conditional on the archived mathematical results cited below. No end-to-end Lean claim is made. All paths below are relative to research/akita-completeness at 6e9f3ab2d, with P denoting pooledcost/. The experiment is the fixed admitted input and ordinary query, shared ideal setup and original direct fp32 law in historymass/README.md. Use the six base-eight response slots in reference/model.py, original colex masks, nonce ordering, first successes, stops, and 4,096 attempts. There is no conditioning on arrival, readout rank, a measured energy, or a successful prior search.

Let H₃ be reaching the L3 search and exhausting it. Let I be the set of active (nonzero) rows of the 1,024 by 2,560 native digit matrix M. Write τ for the sum of the two large-field rank losses on deleting its columns 0 through 639. There is a deterministic test on I below depending on L and h. For **each** input satisfying the stated test, all active values and query otherwise arbitrary within admission, these bounds hold.

| τ at most | L | h | Minimum earlier height 8 | 10 | 12 |
|---:|---:|---:|---:|---:|---:|
|3|7|9|.003873446|.003756298|.003717511|
|3|7|10|.003725311|.003608739|.003570144|
|2|6|9|.003990248|.003872648|.003833712|

The first support test with minimum height 8 covers at least **.994345419 of all 2¹⁰²⁴ binary support patterns**. This counts masks of active labels only. It says nothing about the frequency of τ≤3 or how requests are distributed. The theorem is pointwise after the test. Both alternate-label patterns and any two active classes modulo three pass the second test at height 12. Any one active class modulo three passes the third test at height 12. Thus the latter includes rank one in each field with only 341–342 active labels. There is no claim for all inputs.

## Deterministic tests

All slot numbers are zero-based. Active label i occupies eleven consecutive S1 slots starting at 16768+11i = 256r+j, 0≤j<256. Call it complete in row r if j≤245. The following tests use only I. Distinct tests may select different positions.

* Require one complete active label per row 65–109. In each earlier column c=0,…,255 the height counts the active slots with that residue modulo 256. Require every height at least the indicated minimum. For b=0,…,11 require some c with 1024b≤48c and 48c+15<1024(b+1), and an active slot in column c whose offset u in its label satisfies 8u mod 11 ≤2.
* For p=0,…,1023 let q=(p−171 mod 512)+512 floor(p/512), using nonnegative remainders. For the four b=0,…,11 such that floor((1024b+p)/16) is divisible by three, put c=floor((1024b+p)/48), t=floor((1024b+q)/48). For at least two of these four choices require a row with an active slot at c and an inactive native label at t. Both must be native slots. These first two bullets are exactly the individual placement and isolation tests in P/activity/README.md and P/activity/cert/support_layout.py.
* For each b=0,…,5,10,11 require a complete active label with 65≤r≤108 and 64b≤3j≤3(j+10)+1<64(b+1). For b=23,…,28 require a complete active label with 66≤r and 8b−124<r<8b−116.
* Each row range 78–95 and 96–108 must contain a complete active label with an aligned group of eight slots inside it, i.e. (−j mod 8)≤3. Requiring j divisible by 8 suffices and is all that is used for the coverage count.
* At least 42 of rows 66–108 must each contain a complete active label avoiding [0,32) and all four intervals 64a+[12,22) for a=0,…,3.
* In each b=6,…,9 use two window tests. W(b,l,n) requires an integer start x with 64b≤3x≤3(x+l−1)<64(b+1) and at least n distinct rows in 65–108 such that slots x through x+l−1 all belong to one active native label in that row. Require W(b,L,h) and W(b,10 if b=6 else 9,4).

The labels, starts and rows are chosen before any setup dependence. Tests do not require different label products to be independent. layout.py checks the displayed examples. A label starting in an early partially occupied row is counted in a window only at actual native slots.

## What is inherited and what changes

Use P/thirdloss/README.md and its cited written comparisons. Its ≤23 inactive assumption is used for choosing the indicated geometry and bounding the response moment. Retain τ≤3, use the actual tests in place of counting deletions, and reprice the four response-fed blocks as below.

1. The first two bullets give the retained response integral m≤.000841062, .000798025, .000783776 respectively by the isolated entries of P/activity/README.md, with the same exceptions. These are bounds on that integral, without division by the retained mass. In particular the height 8, 10 and 12 hypotheses are independent of h.
2. The third bullet provides the complete labels in P/fewrows/addresses.md for the eight response groups and six late groups. P/thirdloss/README.md uses the resulting two-mask and readout comparisons, each needing only one chosen label in its own calculation. Blocks 12, 13 and 16–22 have the all-input comparison.
3. For blocks 14,15 use P/thirdloss/openings.md. The four-time slope comparison in P/fullgroups/opening.md uses the **first slot** of the complete label at Boolean specialization, where its layers are exactly 0–7. This does not require alignment. The distinct comparison in P/partials/phase.md uses the aligned **eight slots** within the same label. Their layers in a fixed time column are still distinct modulo eleven since they step by eight, so there is at most one top. The independence test for width ≤508 in P/partials/exposure.md uses all eleven slots. These are separate Boolean specializations, requiring no extra samples.
4. For the first four targets of block 29 use the fifth bullet exactly as in P/thirdloss/ranks.md and weighted_list.py including the low [0,32) exclusion. For the other six, row 108 has an entire active label, hence four slots as required. One active native label somewhere suffices for the uniform reduction in one band of P/jointten/high.md. The rank and cost calculations apply unchanged. All common exceptions and column replacements outside the payments specified below remain as in P/thirdloss/README.md.
5. The sixth bullet replaces the disjoint-window counting argument of P/fewrows/frequencies.md. Only one adequate start is needed per tested character type. All masks except the indicated n may be frozen. In the marginal moment each row uses just one uniform native product. The test can differ for the two types because each pointwise estimate concerns a fixed character. Neither choice uses actual observations.

## A lower width for most test terms

As in P/pairgrid/rows.md and P/jointten/response.md write T for the dual of the native readings, Z for the space supported below address 640, and H for the observation dual extending T with increment at most β = 3832,2813,2686,2686 on b=6,7,8,9. Then dim(T∩Z)=1024τ. For a given rank ceiling t∈{2,3} choose a distinguished target a∈{0,…,9} on which some vector of T∩Z is nonzero, choosing 0 if this space is zero. The choice uses M alone. Requiring support away from a reduces the native dimension to at most 1024(t−1): restriction to this target is linear on each of the two large fields, so a nonzero image costs at least 1024 dimensions.

For a fixed output frequency with both small components active at some target (type 1), at a hit its pullback is in H∩Z. If the frequency vanishes on target a then its pullback is zero in that band. Thus the projected dimension is bounded by β+1024(t−1) in this case, β+1024t in general. Indeed intersecting H with any support constraint adds at most β over the same intersection with T. Use k=1 in the real projector comparison. For type 2 (at most one sign active per target) keep the old cap β+1536 by the simultaneous disjoint shift of P/jointten/response.md, even when t=2. Use k=2. This does not assume a product law for output frequencies.

## Localized Fourier mass for the actual low residues

For type 2 use P/thirdloss/spectrum.md at the new length, four masks, j=1. For type 1 improve its Cauchy step as follows. Use L slots, h masks, j=4. Put p=2j=8, m=2p=16, N=2048L. As in P/pairgrid/projection.md the two-divisor inequality gives a rank-c real orthogonal projector D killing all hit vectors of low digits and the constant at the fixed data. windows.py calls the original strict integer check, with width 128h+1 modulo 16. D may depend on the full setup and frozen offsets. As in P/thirdloss/spectrum.md put

    y(ℓ) = (2ℓ+1−(2(ℓ mod 2)−1))/√84 ,
    Q = yᵀDy−c,     λ=(1−N/(84c))^(−p).

The indicator on a hit is majorized by λ Q^p/c^p. On the uniform digit grid each y is the sum of three independent signs with weights (2,4,8)/√84, so the fourth powers sum to 13/21. There are 16L lanes of 128 sites. Every Fourier coefficient of Q^p is supported on at most m sites and excludes the tap 8.

Recall H₀(d)=1, H₁(d)=0, Hᵢ(d)=2(i−1)(dHᵢ₋₂(d)+Hᵢ₋₁(d)). A centered sign quadratic form with its diagonal deleted, norm ≤1 and squared Frobenius norm ≤d has even moments ≤Hᵢ(d). This is the Gaussian replacement and centered log-series argument of P/eightrows/detector.md, valid also for indefinite matrices: each coordinate enters affinely, even sign moments are bounded by the Gaussian ones, trace zero removes the linear term and the absolute higher traces are at most d. For a positive contraction M on n sites, lifting by the disjoint sign weights and deleting the diagonal leaves norm ≤1, since the lifted matrix and its diagonal are both between zero and identity. The squared Frobenius norm is

    tr(M²) − (13/21) Σ Mᵢᵢ² ≤ Σ (Mᵢᵢ − (13/21) Mᵢᵢ²) ≤ 21n/52.

For D use d=ceil(c−13c²/(21N)). A principal submatrix on a subset of sites can also use d because after sign lifting and diagonal deletion its entries are a subset of those for D.

Fix a set of t lanes A containing n=128t sites and let B be its complement. Decompose Q=X+T+Z with X and Z the two centered principal forms and T=2 y_Aᵀ D_AB y_B. Then

    ||X||ₘ ≤ a = Hₘ(ceil(21n/52))^(1/m),
    ||Z||ₘ ≤ b = Hₘ(d)^(1/m),
    ||T||ₘ ≤ e = Hₘ(n/2)^(1/m).

For T the off-block matrix has norm ≤1/2 since D_AB D_BA=D_AA−D_AA²≤I/4. Its squared Frobenius norm counting both rectangles is ≤n/2. The sign lifting is isometric on site coordinates and introduces no diagonal.

For Fourier support contained in A and of size s=m−v, first average Q^p over y_B. This is an identity on the independent comparison grid, not conditioning the physical tape. In the expansion, terms with i factors from T+Z and f of these T have degree ≤2(p−i)+f on A. Thus only 2i−f≤v contribute. Odd f vanish by simultaneous reversal on B and i=1 vanishes by centering. Conditional averaging and projection to the indicated frequencies are L² contractions. By Hölder the square root of the Fourier mass on this set is at most

    C(t,v)=Σ binom(p,i) binom(i,f) a^(p−i) b^(i−f) e^f

with the restrictions just stated. For i=f=2 and v<4 replace a^(p−2)e² by a^(p−1). Indeed E_B T²=4 y_AᵀD_AB D_BA y_A is a positive-contraction form, and its constant cannot contribute at support size greater than 2(p−2). For v=0 use instead C(t,0)=√Hₘ(n/4): every one of the m variables must be on a different site so only the site-off-diagonal part of X contributes. Its norm is ≤1, and its squared Frobenius norm is at most Σ(Mᵢᵢ−Mᵢᵢ²)≤n/4 for M=D_AA. This last comparison deletes the entire site diagonal before sign lifting.

Summing over lane sets, the grid Fourier mass of Q^p at size m−v with exactly t occupied lanes is at most

    min(Hₘ(d), binom(16L,t) C(t,v)²).

The alternative follows from the full grid moment. In particular no projector independence is used.

Let U(t,s) be the P/thirdloss/third_spectrum.py sum through s nonzero taps with exactly t lanes, before grid density. local.py repeats the summation grouped by t and checks equality to the archive routine. It is an upper bound for the expected squared conditional biases in this bin apart from ρ=(2³²/q)^2048. It uses the actual colex support and signs and Hölder over the h rows. Summing through s rather than at s only increases the bound. For v=0 the .777^m improvement of P/thirdloss/spectrum.md still applies: each fixed support of size m has coefficient proportional to a product of the transforms of y. The weighted Cauchy argument uses groups defined by site support and the tap order classes, preserving the number t. Lower support bins do not use this improvement.

Apply Cauchy in each (t,v) bin and then Jensen on the raw setup. For v=0,…,5 add

    Σ_t √(ρ U(t,m−v) min(1,binom(16L,t) C(t,v)²/Hₘ(d)) r_v),

where r₀=.777^m and r_v=1 otherwise. Add √(ρ Σ_t U(t,m−6)) for all remaining smaller supports. Calling this total R, the unconditional raw character bound with local passage is

    λ [ H_p(d) + R √Hₘ(d) ] / c^p .

This argument is on the prior setup and fixed frequency, exactly as in P/jointten/response.md. The estimates do not assert that given a setup every frequency cancels. In particular they do not multiply distributions of different T₂ images. The rounded values in split.log are ceilings for display. All arithmetic in the test uses rational upper roots.

## Pricing the frequency split and the actual selected histories

Use the retained line from P/fewrows/README.md and all prices from P/thirdloss/README.md except for the four response groups and their contributions as partners. The new comparison uses precisely the same polynomials at the same seven physical block/class pairs and the separate class-three partner polynomial of P/fewrows/few_prices.py. In P/jointten/response.md write L for the linear sum, G for the centered square sum and J for the nonnegative sixth correction. For each of L⁴, G² and J the independent-grid estimate and the type-2 linked norm estimate stay unchanged. For type 1 write ε≤E for the new smaller and larger bounds. If N is the previous total Fourier norm upper bound, pay

    ε N + (E−ε) N* .

For L⁴ and G² let z be the nonnegative list of weighted coefficients and M the previous one-target norm bound for the corresponding base polynomial. Use N* = M^r [(Σ z)^r − (Σ z−max z)^r], r=4,2 respectively. Indeed a term in the ordered expansion can only have nonzero frequency at the distinguished target when that target occurs in the tuple. For J use N*=max dᵢ Σ_j specⱼ⁶ for the weighted sixth coefficients dᵢ. An individual partner known different from the distinguished target uses N*=0. This selection of terms does not subtract bounds on actual norms: all expressions are sums of triangle-inequality payments. Including the full norms again in the type-2 bound is safe. Keep the exact same first-success density and tangents from P/jointten/joint_price.py.

Measure positive increases in the two respective coefficients of v and w₀=.003982 from P/thirdloss/third_price.py. The baseline numbers in P/thirdloss/third_price.log already include the unchanged payments. For each of the four groups use the two positive increases from the new and old thresholds and remainders, with weights 8/5 at images 98,99 as before. Add the following increases for partners.

* At μ=3, for block 14 add twice the componentwise maximum increase at one fixed partner in block 7 or 8 with share w₀, using the wider bound. For μ≤2 this term is absent. The quantity μ is the rank of the native restricted dual projected to offsets 28–63 in each band, in units of 1024, as in P/thirdloss/openings.md.
* For block 15 each of ten possible partners is the target 86+j with 0≤j<10, in block 8 or 9. Their base polynomials and caps coincide. For the threshold coefficient use 12 times the larger individual threshold increase at share .3w₀. Indeed at most three omissions charge multiplier 2, while all others charge at most .8, giving ≤6+7·.8<12. For the remainder coefficient pay the full two copies at all ten positions times .3. At most two partners can be distinguished (at most one per block), so for the wider and smaller increases Y,y this adds .3(4Y+16y). These bounds use only increments, also when the maximizing width pattern changes. They preserve the positive-rank fallback of at most one omission since the same upper threshold and remainder increments cover it.

Let a,b be the archived upper coefficients .347276971,.097104203 for μ≤2 and .348795053,.091757077 for μ=3, augmented by the displayed increments. Let u be the retained weight, v its integral, z the upper image integral less Bv for B=19190611/32000000. Then z≤av+bw₀. P/eightrows/means.md and P/fewrows/README.md yield the line on the same retained mass

    (158746444329/160000000000) v − .79548(Bv+z) ≤ .64(200/199)m .

The exact denominator is positive in each case. Substitute, divide and add .000018364866 (the same .000017923467 and .000000441399 as in P/thirdloss/README.md). This yields the table. The maximum over μ uses the first case in each row. For τ≤2, μ=3 cannot occur. The prices retain all earlier selections through the cited subprobability comparisons. They concern H₃ alone. No bound for later searches follows here.

## Counting support patterns

The auxiliary counting measure takes each label independently present with probability p. For the fraction of all binary patterns use p=1/2. This does not resample an input in the probability theorem.

All layout tests except isolation are increasing in the support. Use the product of their individual success probabilities as a lower bound by positive association. For completeness this follows by conditioning on one bit and inducting on the rest: the two conditional mean functions are increasing in the bit so their covariance is nonnegative by p(1−p) times the product of their two increments. Iterate for intersections. For each fixed complete-label, top-free or aligned test the failure chance is (1−p)^n for the number n of candidates. Here use the stricter aligned starts. The 43 last-row sets are disjoint, so add the probabilities of zero and exactly one failure. Every height is binomial with 44 labels.

For W(b,l,n), enumerate possible starts x in order. The candidate labels are exactly those starting in x−(11−l),…,x, with four labels per index and disjoint sets at different indices. cover.py checks this equality against the direct slot enumeration. Thus consecutive count increments are independent binomial(4,p). The finite dynamic program keeps the last 11−l counts, discarding any history attaining n in a tested window. This counts the exact failure probability. Positive association still applies across the different tests involving common labels.

For each of 66 distinct matched-address patterns in the isolation test, the four lists of ordered pairs (active label, inactive label) have 16 or 28 possible pairs apiece. Remove identical-label pairs. Within each whole pattern all remaining labels occur at most once, checked explicitly. A list of size n fails with probability (1−p(1−p))^n. Add the probabilities of zero or one successes in the four independent lists, then sum over the 66 patterns. Subtract this union bound from the increasing-event lower bound. For p=1/2 and the first row with minimum earlier height eight the increasing-event probability is at least .994521285 and the isolation loss at most .000175867. The direct unrounded difference is at least .994345419. The second row at minimum height ten gives .952660890. The first row at p=.6 gives .999577428 or better. See the output of cover.py. These fractions concern potential supports regardless of realizability or rank.

## Replay and scope

Use a fresh working directory with assertions enabled. Set STUDY to the absolute research/akita-completeness directory at the indicated checkout.

    DIR="$STUDY/original/l3/dispersed"
    cp "$STUDY/columnlaw/sparse/levels.txt" .
    python3 -B "$STUDY/lowcost/tariffs.py" prices.json > tariffs.log
    cmp tariffs.log "$STUDY/lowcost/tariffs.log"
    python3 -B "$DIR/layout.py"
    python3 -B "$DIR/cover.py"
    python3 -B "$DIR/gen.py"
    python3 -B "$DIR/split.py"

split.py uses local.py, increments.py and windows.py. Run gen.py before split.py to recreate the tables read by the imported archived functions in increments.py. It checks all four original group totals against P/thirdloss/price_windows.log. It relies on the previously checked tariff domination for those same coefficients. The projection search uses a floating heuristic only to propose a minor size and checks the necessary strict inequality using integers. The prices and coverage use integers and rational arithmetic. In the output of split.py the value −9 denotes the (L=6,h=9,τ≤2) profile and high=1 denotes μ=3. Each total lists earlier heights 12,10,8 in order, in billionths.

## Separate check of the direct score

The older unclamped score in P/directscore/README.md is needlessly large at negative image deviations. On zero image energies and zero low and middle energies, the polynomial score alone is above the clipping threshold even though the response part vanishes. In the earlier scratch Fourier reduction (../rad-audit/review.md), replace r by max(−5/2,r) in **all** columns of X without any surcharge. This changes a statistic in the proof only. The modified verify.py uses this clamp throughout the direct frontier check. It confirms the same threshold 3800 and bound .003971520758 on the intersection with H₃; the same raw sufficient inequality E min(5522500,(X−1850)₊²)≤16102.066657 also holds as an implication. Replay via python3 -B verify.py "$STUDY". The broader support theorem above uses a separate integrated method and does not bound that moment for general requests. In particular the support test fails for a concentrated cluster of active labels, for the all-active support (no isolation), and the rank prerequisite can fail independently of placement.

## Supplement without any isolation condition

Drop the second bullet of the deterministic tests entirely. Keep the rest with L=7, h=9. For τ=0 at earlier height at least 8 the bound is **.003828032**. For τ≤1 at earlier height at least 12 it is **.003988299**. Thus the first covers at least .994521285 of all binary layouts before the rank requirement. These layout conditions are preserved on adding active labels. The rank restriction must still hold separately. For example, having the first 640 columns of M zero guarantees τ=0. With h=10 at the respective earlier heights the bounds improve to .003817149 and .003957790.

Use the non-isolation lines m=.001280204 and .001233561 of P/activity/README.md. For a rank ceiling t=0 or 1 make these changes to the proof above.

* The native dual inside Z lacks at least one large component altogether. In the P/fullgroups/opening.md comparison this permits **all ten** targets of block 14 with the same common four-time list. At any failure choose a target with nonzero multiplier. The ratio at the chosen aligned row follows from this same missing component, and the list is common to every possible target, so there is no extra union payment. Use one whole group of ten class-three images in place of the nine and the single. The original exception reserve is sufficient.
* In the zero-readout comparison of block 15 the sum of the supported widths is at most 7410+1024t by P/thirdloss/openings.md, since the native contribution is at most 1024t. This is 7410 or 8434. The affine translate still takes the extra dimension as there. Keep every old cutoff including omission at 2850. There are at most two omissions. Repeat the same threshold and remainder maximizations at the new budget, checking that they still cover positive readout ranks by the assertions in add15. Keep all potential partner payments and use the conservative increases 12x and 6y where x,y are the positive increases per partner at share .3w₀.
* In P/thirdloss/ranks.md the dimension before the binary observations decreases to D=6646+1024t. Hence take D₀=D+255 and D₁=D₂=D₃=D, with the same affine restrictions. At all p=0,…,Dₐ use the already tested tap count 29. The strict rank inequalities and margin ≥69000 millibits are checked by the original weighted_list.exponent, conservatively keeping every original exception. The four prices thus each use the t=29 line of band_charges.log. The partner factors and widths of the remaining argument are unchanged.
* For type 1 in blocks 6–9 use the localized comparison with cap β+1024t for **every** frequency. Type 2 retains the earlier cap β+1536. The increments for adaptive partners use those same conservative caps for all ten positions.

The new ceilings in billionths for (coefficient of v, coefficient of w₀) are (2217250,286326) for block 14, (36486480,13858028) for the first four of 29, and (150785782,34244921) or (169705544,35305041) for block 15 before the response increments. The final calculation uses the same retained line and exclusions. Run the following after preparing prices.json as above.

    python3 -B "$DIR/zero.py"
    python3 -B "$DIR/better.py"

gen.py reconstructs the archived levels and opening quotes from their coefficients with digest verification as inputs to the original tariffs. It does not re-prove the already cited signed bounds. zero.py checks the new finite budgets by calling the archived computations. It changes the local process variable SHARED in the block-15 price function only to set the indicated smaller budget. The four probability columns printed by better.py correspond to earlier heights 8,10,12,16. Entries above .004 are simply upper bounds that miss the target.
