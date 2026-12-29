# Joint mask grade, largest radius and excess at the ordinary endpoint

Assume the weak lift on the fixed returned root proposal. Use Stock.foldParts, Stock.next, the actual L1 and L2 tables, the positive comparison of mixedpair and the ordinary branch and weights of phasegain. This proof prices a part of the earlier integral. It does not claim that the full L3 rate has been reached.

Take the eleven-cell mean assignment N₊ only. For k in [0,512) define N_k on the two sides k,k+512 exactly as in mixedpair, with row weights 1,2,2,2 on the 128 physical entries of each output. The prospective 30-mask L2 tuple is ξ. Put j=(3k+2) mod 512, a_k=4,3/2,3/4 according as j<80, 80≤j<240 or j≥240, and set

    M=max_k N_k,    S=Σ_k a_k (N_k²−11500²)₊.

All radii in the result use the actual positions. Each affine image, digit exposure and comparison has its own marginal. In particular there is no product approximation of the 512 radii.

## Interface to the ordinary price

Let e,y be the unrestricted L1 and L2 endpoints respectively. Fix e when integrating the earlier comparison, and include the independent uniform y and prospective ξ. Take the same retained submeasure of the earlier history H as in ncphold, including the additional rank and likelihood restrictions below. Before these restrictions take the actual unnormalized earlier law lifted to the common grid as in ncurve. A factor ≤1.10 through L1 suffices for those local estimates, paid outside. Average over e using its unrestricted law. Call the normalized earlier submeasure μₑ. All the new exclusions can be imposed before introducing positive weights. No claim of a uniform law under a first-success conditioning is made.

For the chosen ex ante grade parameters and norm grid let U_j be the increasing convex opening majorant of adapt with phasegain's correction, in bits. The response and phase factors, the donor opening row costs, and all other terms outside this opening split stay in their original places. Set

    I={12,13,16,…,22},  R={0,…,11} except 6,
    w₁₂=w₁₃=.09, wᵢ=.65/9 for i=16,…,22,  t=Σ_{i∈I} wᵢ,
    Lᵢ=Σ_{j=8i}^{8i+7} U_j(o_j),    P=2^(Σ_{r∈R} Lᵣ),
    cp(t)=Σ_{r∈R} pair(U_{8r},t),
    Wᵢ=1_good · P^(1/t) · 2^(Lᵢ/wᵢ).

Within each row the eight functions coincide in the price schedule. Take Cᵢ to be 2 raised to the row4 or row16 log price of adapt at power 1/wᵢ, as appropriate for that held row. Use the submeasure

    dνᵢ,ₑ = Wᵢ dμₑ dy / (1.02 Cᵢ 2^(cp(t)/t)).

Here 1_good includes all CP variation tests and all point restrictions for which one takes the ordinary branch. In any single upper integral one can drop every test except those needed for that row and marginal. These restrictions involve no ξ. An indicator depending on ξ, including selection, a grade or a radius, is kept separate. All estimates below apply to every i with the same upper numbers, and for any fixed choice of the U_j. The only properties used are the held-row endpoint and CP charges just displayed, including their invariance under the ncphold variations. They hold at each e.

Write b for the **preceding** threshold in phasetable, with b=0 for the first bin. On removal of the common overlap exception let D_b be the event of using the specified bin. By packed, it has probability ≤d, with d=1 if b=0, otherwise d=15·2⁻ᵇ. The entries J in ngradetail, divided by 100, are upper bounds on

    log₂ ∫ 1_{D_b} 1_{n<M≤m} 2^(s S/10¹²) dνᵢ,ₑ dξ de.

The M lines use 1_{M>n} only. The rows are in the order n=11500,12000,13000,…,25000 with m the next entry or 26000 at the end. For example the M line for b=0 gives −18.79 at 11500, −22.40 at 12000, −29.99 at 13000, −53.69 at 16000 and −87.85 at 20000. The schedule uses an enlarged failure event and may conservatively charge more than one test to the same tuple. One can always take the smaller of the printed answer and the unconditional answer when both use the same restrictions.

For insertion use the ordinary adapt cost with first top 11500, last top m, subtracting slope_j·(bot²−11500²)₊ at each interval, with 0≤slope_j≤α a_k for its high destination j. Choose s≥10¹²α/t. If E is the resulting exponent including the original cp(t) and phase gain, the main term on this band is at most

    2^(−E+tJ) d^(1−t)

before outside comparisons. This follows by inserting 1_{n<M≤m} 2^(αS/t) in each held row and the phase in the other rows, as in nholder. All factors use the same bin indicator. On the unheld rows the phase comparison is uniform for each fixed donor-mask tuple, so d is still available. On the held rows the grade is already in J. Interpolation between displayed s uses convexity of the log moment. For the disjoint band sum one must retain any image-parameter restrictions of phasegain, in particular charge each distinct residual allowance unless its choice was measurable before observing images.

## Simultaneous charge on the masks

For b>0 cover D_b by two events. The first, on rows 23 through 28, is failure at b of the five-row or left six-row test. Its prior mass is at most d₁=10·2⁻ᵇ. The second, on rows 24 through 29, is failure of the right six-row test and has mass at most d₂=5·2⁻ᵇ. These estimates use all four costs in maskgrade and the additional binary test in packed. They do not require independence of the tests. Use one event of mass one for b=0. Work separately on each such event G with upper mass a and row set C.

At fixed H,y the masks are independent before the event. For a real linear functional with coefficient vectors u_i and any integer R≥1, split its exponential over C and its complement. On C use Hölder with powers R and R/(R−1), with the usual limit at R=1. For every complex z this yields

    |E_ξ 1_G exp(z⟨u,ξ⟩)|
    ≤ a^(1−1/R) K^m exp((21/160)(Re z)² Σ_i ρ_i ‖u_i‖²).

Here ρ_i=R on C, δ on the m exceptional rows of nswap, and 1 elsewhere. The ratio δ and prefactor K are at index 2 of choices, counted from zero. In this application no exceptional row belongs to C. In particular if C includes row 29 and a compression upper is present we first use the partial-grid comparison below and remove that row from the exceptional list. If C excludes 29 the original exceptional list is allowed. Only when r=5 do we take the mixed multiplicity 10, on the partner of opening 64. At r=4 use the direct trace alternative, including at the hit of opening 109.

Apply the circle coefficient calculation of nquant to the entire function on the left, then integrate over the auxiliary real standard Gaussian vector as in nquant. Every directional even moment on 1_G is bounded by the same radial comparison with covariance Σ_i ρ_i A_i A_iᵀ and the single prefactor a^(1−1/R) K^m. Here A_i is the actual local mask-to-output map. The row multipliers preserve paired eigenvalues. The same calculation works for the capped one-pair positive part by ncount. The trivial cap costs a, which can be enlarged to a^(1−1/R). This is a comparison of unnormalized integrals, also when the grade depends on exactly the same ξ as N_k.

Consequently, for the submeasure 1_G dξ/a the marginal mask estimate of nquart with those covariance weights costs one extra multiplier a^(−1/R). This normalized submeasure has mass at most one at each earlier history. The choice of R is free for each k, endpoint knot and radial threshold separately. In ngradetail the function norm rounds the extra multiplier upwards in units of 2⁻¹²⁸, tested by integer powers. The conditional marginal estimates are minimized before summing or passing to the quantiles. This does not impose different masks in different pairs.

## Marginal tests retained with Wᵢ

At each k and upper endpoint knot B keep the actual endpoint energy E of ncurve through E≤224rB. Use the three positive tests of ncurve and nquart. For precision, before adding separate deterministic allowances, let Z₀ bound the ordinary physical energy with its multiplicities, Z₁ bound max_f 2S_f for the regular frequencies with no extra mixed-partner weight, and Z₂ bound the maximum of the two quartet alternatives of nquart for the full weighted operator. The latter uses the indicated multiplicity 10 only when r=5. Use the actual energy and evaluations in these tests, with the displacements of uncertain high and partial digits replaced by the uniform norm bounds in their proofs. This makes the tests depend only on retained readings. In line, par and en take the exponential intercepts and slopes (v_j,w_j) of these three tests at their fixed choices before seeing H, including w_j log(1/α_j) in v_j, for α=(.08,.05,.86). Define

    Y=max(2⁻⁵, exp((Z₀−v₀)/w₀), exp((Z₁−v₁)/w₁), exp((Z₂−v₂)/w₂)).

The three expectations at fixed e after removing Wᵢ are at most α_j. By the CP variations of ncphold this gives ∫Y dνᵢ,ₑ≤1.04. Only this first moment is used. In particular the three tests need no joint grid substitutions at their different slopes. The deterministic additions to the four matrix ceilings are made after testing Y. If Y≤2^(l/4) the resulting ceilings are those of onecap and single. A nonpositive ceiling in onecap makes that interval empty. The ratio subdivision is nfixedcp, using the indicated Y throughout that subdivision. The overflow above 2^162 costs the cap times 2⁻¹⁶² before multiplying by 1.04.

Apply ncphold with the 24 retained source columns and the at most three retained O₁ interior rows of this k. Keep no affected low or middle word in Y, charging each as arbitrary. Keep no contribution of row 109 to an affected high, using the uniform high displacement there. Keep the applicable opening exposure only for the interior hits. The consistency hit on the first side of row 29 is still arbitrary in this variant. D₁ upper and either compression upper may also be charged as in ncphold when C excludes 29.

When C includes row 29 and the D₁ upper is needed, use the marginal D₁ substitution of ncurve *before* the CP variation. After complete the late T₁, A₁ and late B₁ readings are auxiliary grids. Drop all restrictions on them and on the prefix except those needed in this marginal. The D₁ projection on [132,218) keeps the first 32 big slots, D₀, F and all of S₁. In particular it fixes P, Lᵢ, the relevant endpoint tests and every other variable in that k's likelihood. No early B₁ cell or compression upper is needed in this case. Thus the desired D₁ upper may be replaced by a fresh grid, keeping its forced last zero. Drop its rank indicator after substitution. This grid is now fixed in the CP variation.

For a compression upper, use ntiny in exactly the same order. On the D₁ branch release its reduction first at fixed S₁, first 32 slots, D₀ and F. On the B₁ branch the needed late formal products were already substituted by complete. The first 32 setup slots determine both compression operators. The bit source in ntiny can be varied without changing P, Lᵢ, the needed CP test or the other entries in Y. In particular the A₁ partner is independent of the late B₁ grids there. Keep the prefix in the averaged Fourier comparison of ntiny. As with nedge, impose its likelihood truncation on the original marginal before weighting, with the variation errors charged on bounded tests. After the upper substitution drop that truncation and fix the resulting uniform grid in the CP step. At most twenty logical positions remain arbitrary, entering the test only through the uniform bound below. The new substitutions are individual to a tested pair. The common earlier law can intersect all the corresponding weights before using any single integral.

At each k drop unneeded restrictions, apply those marginal substitutions, average P at fixed y by ncphold, then apply the appropriate held-row price over y at fixed remaining data. The retained test is independent of y. This removes Wᵢ at precisely the normalization of νᵢ,ₑ. Average the resulting Y tests under the earlier law as in nquart. This order does not require a CP estimate conditional on the original D₁ or on the original compression. It also does not apply a total-variation bound to an unbounded cost.

## Covariance weights in the checks

Start with the ncurve physical classes. Count 11 means in the ordinary base cost, ten common and one changing sides at k=192. The extra weights beyond one are as follows.

* For C containing 23, the first side of row 23 is always in F. The other side is in F for k<64, a fresh T₁ digit at 64≤k<192, and a mean from k=192 on. Add R−1 copies for each F cell. When the fresh digit occurs, move it out of the fresh list and add R copies to F. It has the same individual grid bound there. This is a Jensen list using only the marginals. A zero reading costs no more than a grid. The F list length is now f and the log energy contribution becomes energy(s,f) in place of energy(s,18).
* For C containing 29, the first side is a mean at k<192, arbitrary in the consistency range 192≤k<224, a grid with multiplier R on [224,432), and binary thereafter. The other side is binary for k<240 and 256≤k<320, a partial grid at 240≤k<256 or 320≤k<328, and zero elsewhere. The early B₁ case uses nedge on each F summand. This charges its weighted grid moment even when the multiplier is R, since the projection holds before extending the grid. On unshifted spectra use mean bound m+1 for a forced final zero and on quartet spectra use m+2.
* A partial compression grid of multiplier R costs an ordinary grid at that multiplier in the energy plus 2560R for the omitted coordinates. For the quartet transform the omitted portion has norm at most √(112·20·64)<430, the restricted mean at most 60. At denominator c any t>4760 with Rt<c gives log bound gg(t,60,1,q)+430²R/(c−Rt) by the squared norm inequality. The same bound at q=1 suffices for a single frequency.
* Each extra mean costs 12544 in trace and 7168 in the two operator ceilings. Each extra binary cell costs 50176 and 28672. Indeed their respective physical energies are ≤56 and ≤224, and the norm costs follow from the quartet bound ≤112 times physical energy. Each newly arbitrary omitted cell costs 3211264 in trace and 1432804 in each operator ceiling. For the R−1 additional copies of the consistency cell add these trace costs to the exceptional trace and the corresponding operator cost only to the full ceiling. This uses the proportional trace splitting in nswap, which allows different categories in the same mask row.

All counts are upper counts. Spectral and energy tests may include unused ordinary grid entries in their intercepts. In elines the small extra 10⁻¹⁴ covers subtraction rounding. Indeed at the tabulated slopes the subtracted energy has magnitude below 1000 and the 32-digit outward arithmetic in nfixed has error below 10⁻²³ on that sum. All other formulas use the same upper roundings as nquart.

## Quantiles, true earlier tails and optional cuts

For each of the two enlarged tests of prior mass ≤a, the preceding comparison gives an upper integral for 1_G/a times each single-pair tail and capped positive part, at fixed e. For the M bound, use the one-lane affine envelope of ncurve on each k separately. In limit the numerator over hq⁴ is the larger of the constant-lane price at 16 and the sum of the grid price and the vanishing-slope allowance at 64. Dividing upwards and summing gives an upper bound in units of 2⁻¹⁹². For S use the conditional-event quantile argument of ncount and the endpoint marks of nctail, with R=11500 in place of 9000 and cap 1,008,000,000. In particular for every endpoint of mark m the event

    M≤26000,    4S>costs[q][m−1]

has conditional mass ≤2⁻ᑫ on the lifted measure with Wᵢ and 1_G/a. The sign of a shift or the dependence of a grade on ξ is irrelevant at this step. Use the distribution of nholder to bound the integral in a radius band, keeping no more mass than the M bound at its lower endpoint. Multiply back by a and sum the two upper estimates. This proves ngradetail.

The file nactual uses the unweighted earlier comparison instead. Keep ncurve's affected low and middle estimates with the same split b=c−a there. At k=192,…,223 use nedge's first 98 coordinates at multiplier R if the test involves 29, otherwise at multiplier one. Its remaining 30 unknowns have transformed norm ≤√(112·30·64)<465 and energy ≤3840. The same numbers can be used at the partial compression positions. Charge the weighted spectral cost at denominator b on the clean side only, then multiply the log by b/c as usual. The unweighted frequency test needs only a single frequency, so the q=25 enlarged partial cost also suffices there. As in ncurve, early B₁ is integrated at its actual denominator c after removing all earlier terms with uniform bounds, with the convex upper charge at b in the clean test. The earlier likelihood truncation now includes the consistency marginal of nedge. This last marginal is never presumed to hold through P.

In ngradecut the lines b … M and b … S are upper log₂ bounds in hundredths on the true normalized earlier integral before the Wᵢ weights, with D_b. The S line includes M≤26000 and thresholds 10,20,35,50,70,100,120,150,200 billion. For instance at 35 billion the upper log is −51.59 for b=0, −100.01 for b=70, and −144.23 for b=120. These figures exclude the common factors and prior omitted mass. The additional S restriction in this script is as follows.

For a preceding threshold b and mark m put q=min(149,163−b−m). Within M≤26000 retain only 4S≤true[q][m−1] when q>0, and discard that mark altogether otherwise. Here true is the earlier cost table for that one enlarged test, on 1_G/a. One can assign the grade overlap deterministically to its first covering test. The event of violating these restrictions, summed over all preceding thresholds and the two enlarged tests, costs less than 2⁻¹⁴⁷ on the normalized comparison. Indeed each mark has mass ≤2^(1−m) on the unrestricted endpoint. For q<149 the total cost is at most 13·15·214·2⁻¹⁶³, also bounding q≤0. For q=149 use 2⁻¹⁴⁹ times the sum of the prior mass bounds, which is <1.005. Together these are <2⁻¹⁴⁷. Charge this on bounded events before weighting. This cut uses none of the late donors whose means define N₊. It can thus be retained through the ordinary response integration.

For a fixed m under νᵢ,ₑ 1_G/a, cap the previous S thresholds by this deterministic true threshold and by 4Σ a_k(m_top²−11500²), where m_top is the upper radius of the band. Put all remaining mass above quantile 149 at that cap. The cap may decrease with the mark m. Use the running maximum over marks at each quantile, as in trim, before performing the stochastic comparison with the geometric mark distribution. The resulting thresholds are increasing in each index. A removed mark needs only zero in this procedure. The M limit remains valid after the extra restriction. This proves the new J entries of ngradecut with exactly the insertion rule above, after charging the one stated additional loss. The M and S lines themselves do not require that cut.

## Costs outside the integrals

Use all base errors of mixedpair and phasegain before these steps. Charge ncpgeo's aggregate CP test at <2⁻¹⁴⁸ before the T₀ density and L1 proposal price. The union of earlier pair tests, including nedge, the D₁ and compression comparisons, and the grade-180 L1 mask tests of ncurve, can use <2⁻¹⁵⁸ on bounded events after the corresponding densities. Here no Boolean removal of O₁[65] is needed. The F and O₁ marginals use the fixed root and unrestricted e throughout. Impose each required marginal truncation once before the different upper estimates, and drop all unused indicators at each application. No charge to repeat those tests by the number of grades, thresholds, sides or slopes is necessary. Earlier and later image exclusions and the common overlap exception remain separate.

The first-passing comparison of carry/argument.md can be used once at L1 and once at L2. At L1 the normalized earlier convention 1.10 already includes that factor. At L2 allow ≤1.01 on the prospective main terms and any new prospective omissions. The original event is a submeasure of the fresh-proposal law up to these costs. After restricting to where previous comparison conclusions hold, extend Z₁ on other histories via balanced digits of the integer response and discard the passing indicators. The same upper estimate applies if the indicators are retained. There is no inverse probability for an observed grade or for passing at a particular nonce. When using the factor-four main convention of adapt, one may conservatively include a further 1.10 for the normalization and the indicated 1.02 CP price if they were not already accounted for.

## Reproduction

Use the paths of nquart, ncphold and ncjoint and run the following in a scratch directory. The prefix nb designates tables for the Wᵢ comparison, na the earlier comparison. The case R=1 of side 29 also works with side 23 by dropping the grade indicator for its one-pair estimate.

    for r in 1 2 3 4 6 10; do python3 -B ngradebetter.py "$r" 29 "nb29-$r.json"; done
    for r in 2 4 6 8 12 16; do python3 -B ngradebetter.py "$r" 23 "nb23-$r.json"; done
    for r in 1 2 3 4 6 9; do python3 -B nactual.py "$r" 29 "na29-$r.json"; done
    for r in 2 4 6 9 12; do python3 -B nactual.py "$r" 23 "na23-$r.json"; done
    python3 -B ngradetail.py full 0 12 26 35 45 55 70 80 90 100 110 120 140
    python3 -B ngradecut.py 0 12 26 35 45 55 70 80 90 100 110 120 140

Each output JSON for J is indexed by the lower radius n and contains the signed hundredths of bits at s=0,100,…,2200. The file name uses the preceding threshold. There is no coverage claim for M>26000 in these files. The separate ncap.py calculation uses the corrected nquart proof and gives at most 2⁻¹⁴⁹·⁰⁶ for M>26000 through L1, including the density and all individual local losses. This is the only step here that uses the 65 half-row comparison of ntiny. On its lost Boolean axis keep the original h mask cost of nfixed as in nprice. No 2⁻¹²⁶ term is required at these large radii.
