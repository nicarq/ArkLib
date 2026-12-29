# Keeping prospective N costs through an opening weight

Use the original weak-lift law through X₂, the ordinary endpoint branch, the N₊ assignment and common positive comparison of mixedpair, phasegain and nctail. Omit all the exceptional sets charged on bounded tests in those arguments. The result concerns a **single** prospective L2 tuple, before selection. It uses neither changes to the experiment nor any independence of the N coordinates. No special placement of the raw slots used to vary the opening is required. The argument is that the CP reweighting affects the distribution of the earlier array, while leaving the conditional L2 mask calculation untouched.

Use nholder.py after nquart, nswap and ncount. Run nphases.py 2, nphases.py 4 and nphases.py 6 for the additional joint tables. Use ncall.py and ncjoint.py as dependencies. The arithmetic routines of these scripts take their cell and opening bounds from those proofs.

## Precise reweighting hypothesis

Fix the returned root proposal and the L1 endpoint e. Let μₑ be the earlier comparison, normalized as in ncount, with the L2 point y an independent uniform endpoint and the prospective masks ξ independent. Drop the latter two variables from the notation when working only on the preceding data H. In particular H includes the array used for N. The earlier normalized comparison has mass ≤1 and includes the required good weights for the nquart conditional likelihoods. A further mask-independent indicator may always be imposed. The base comparison prices through L1 are outside the calculation. In the ncount convention this costs at most 1.10, plus omitted masses. If using the direct product comparison of adapt keep its density charges and, conservatively, also allow 1.10 for this use. Do not discard a bounded-probability exceptional set after multiplying by opening weights.

Let A,B be nonnegative functions of H and y with no dependence on ξ. Write γ=g/8, η=1−γ with g in {2,4,6}. Assume

    E_y B ≤ C  for each H,
    ∫ B A^(1/η) dμₑ dy ≤ C D^(1/η).

Both conditions are imposed at each e. They imply for every nonnegative J(H),

    ∫ B A J dμₑ dy ≤ CD (∫ J^(1/γ) dμₑ)^γ.

This is Hölder using the measure B dμₑ dy, followed by the pointwise inequality. In particular the law νₑ = BA dμₑ dy/(CD) has mass at most one. Under this law take the same independent ξ and then allow any further restrictions. The statement below extends to ξ-dependent restrictions after this step by positivity. If the constants are chosen uniformly in e, use the original uniform endpoint e distribution. This construction does not entail a product statement after restricting to a passed proposal or grade.

## The CP factor in mixedpair

For a fixed numerical grade schedule take P of adapt on the eleven rows, t the total of the held weights, and a particular held row i with weight wᵢ. Set A=P^(1/t), and use the opening price of row i to power 1/wᵢ as B with its good indicators. Let C be the row4 or row16 price before the wᵢ power, on the probability rather than log scale. Keep the critical-point restrictions for that row, including its input success test. Then the endpoint calculation in adapt gives the first inequality for B, uniformly in H. For the second inequality use the original CP comparison at weight ηt, keeping B fixed exactly as in mixedpair. The held rows are 12,13 and 16,…,22. All their data are unchanged by the CP variations. The argument still works with e fixed. Those variations use T₀ on rows 66,…,76 after the earlier comparisons. The S₁ rows contributing to 12,13 are prescribed at the root and e. The raw products in the other held rows use only the frozen prefix. Earlier restrictions not preserved there can be dropped for the CP upper bound. With

    cp(u) = Σ_{k∈R} pair(f(k),u)

of adapt.py, this gives D = 1.02^η · 2^(cp(ηt)/t), with the factor 1.02 allowed separately if already included in the common comparison. Indeed the integral of B P^(1/(ηt)) costs at most C times 1.02·2^(cp(ηt)/(ηt)). Equivalently include the CP-good restriction in B in both comparisons. This gives the price at the **original** row exponent 1/wᵢ. The only change in the opening rate is replacing cp(t) by cp(ηt). No N or Y test is held fixed through this change of T₀. The unheld rows in phasegain receive the phase exponential as before.

## The one-pair tail

For each k at fixed endpoint e, choose the upper b knot from ncall as usual. Use the original layouts of nswap with row 65 and compression tops charged at full price. On the relevant earlier good comparison the proof of nquart supplies a nonnegative maximum test Y(H) with ∫Y dμₑ≤1.04 and Y>2^(−21/4). The latter follows from the floor 2⁻⁵ in ncurve. The pointwise bound needed is that for Y≤2^(i/4) the conditional ξ-probability of Nₖ>n is at most point(i) in nholder.trial. Empty parameter intervals cost zero. The nominal n passed to caps merely chooses the three test slopes for Y before H is observed. It can differ from the actual threshold in num. We retain the single arm j=2 of the colex comparison. This is the nquart calculation *before* dividing the conditional probability by Y.

On each interval 2^(lo/4)<Y≤2^(hi/4) divide point(hi) by 2^(γ lo/4). The integer function inverse rounds this reciprocal upwards in units 2⁻²⁵⁶. Above the last interval use the trivial bound, whose ratio is ≤2⁻¹⁶¹. The recursion discards an interval only if its entire upper bound cannot increase the maximum. End intervals have width at most two integer steps. Thus for the resulting value v=trial/1.04 we have the pointwise bound

    Pr_ξ(Nₖ>n | H) ≤ v Y(H)^γ.

Now apply the preceding Hölder inequality to J=Y^γ. This gives νₑ-probability at most v·1.04^γ ≤ trial. This is the key difference from applying Hölder directly to the radius event, which would lose a fraction of the entire mask exponent. The same argument for the positive part min(1,008,000,000,(Nₖ²−n²)₊) uses ncall's radial numerator and the cap on the overflow.

Summing the single-pair bounds after the one-digit envelope of ncurve, using B from ncall as the knot list, gives the following lower bounds on −log₂ of the ν probability for M=max N₊. The envelope is valid at every endpoint before averaging it. The 1.10 comparison convention, CP and held prices, and all discarded masses are separate.

    n         η=.25   η=.50   η=.75
    11500     24.18     22.50     15.55
    13000     33.86     31.58     22.16
    15000     49.45     43.88     31.04
    18000     71.94     62.11     44.02
    20000     86.62     74.05     52.44
    24000    116.34     97.92     69.32

## Joint price on a radius band

For g=2,4,6 the lines after powers in nphases give an upper bound on

    log₂ ∫ 1_{a<M≤b} 2^(s S/10¹²) dν dξ,
    S=Σ_j a_j (N₊(171(j−2) mod 512)²−11500²)₊,

where a,b are the first two integers on the line and the following columns use the displayed s. There is no omitted tail inside this calculation. These prices concern only the data outside the mixed donors. In particular nphases does not assume independence through the image or opening substitutions.

At each e the one-pair positive-part inequality above gives the input to the conditional-event argument of ncount. The normalized law νₑ dξ is a subprobability. For fixed e and any event of νₑ dξ mass ≥2⁻ᑫ within M≤b, use the conditional excess expectation with n≥11500. The cap is legitimate since b≤26000. Thus at each endpoint and each m in nctail, except on mass ≤2⁻ᑫ, the excess on that submeasure is ≤costs[q][m−1]/4. The marks depend only on the actual endpoint. The bounds are increasing in both indices, by the construction with nonnegative slopes. Let W=Σ4aⱼ. Cap each threshold by W(b²−11500²)/4.

For each endpoint mark assign mass 2⁻ᑫ at the corresponding capped threshold q=1,…,149. Put the remaining mass 2⁻¹⁴⁹ at W(b²−11500²)/4. This measure dominates the upper tails at fixed e because its upper tail strictly above the q-th threshold is 2⁻ᑫ unless there are ties, in which case one uses the last such q. Mix these bounds with the endpoint mark masses of nctail. The final q=150 atom does not depend on the mark. All masses are exact integers in units 2⁻²⁵⁶, and each location represents four times the true excess. The resulting distribution dominates the tails with the indicator a<M≤b as well, and this indicator has total mass at most the upper allowance from allprice at a. Truncate the distribution to that much mass from the top down. Its tail is the minimum of the previous tail and the mass allowance, so still dominates the desired integral of any nonnegative increasing test. Finally round the excess location upwards to a multiple of 10⁸ and integrate the exponential. This proves dist and price in ncjoint.py. The term in bits interpolates by convexity between listed slopes. A fixed grade event of mask probability d can additionally reduce the mass allowance supplied to dist to its minimum with d, because the entire tilt ν is independent of ξ.

## Insertion in the ordinary main price

Take one fixed schedule at an ex ante grade. In adapt use grid[0]=11500 and last ceiling b, and replace each subtraction bot²·slope by (bot²−11500²)₊·slope. Use slope at most α times the corresponding weight 4,1.5,.75, with α≥0. Replace cp(t) by cp(ηt) using the *same* opening functions f obtained from that grid, and let E be the resulting bit exponent. Retain the ordinary phase bound unchanged. Let J be the preceding joint log price with s=10¹² α/t (possibly rounded up), on the indicated band. Supposing the chosen mask grade has probability ≤d, the main charge in place of 2^(−E) times the grade mass is at most

    2^(−E+t J) d^(1−t)

before the outside comparison constants. Indeed distribute 1_{a<M≤b}·2^(αS) among all held factors with exponent 1/t in each, and place the phase factor among the unheld rows as in phasegain. In each held term use the above integral. In each unheld term use phasegain at fixed donor masks, dropping all radius restrictions and integrating only over the grade. Hence each unheld factor gets d, since the grade reads only the masks in rows 23 through 29, which are fixed during those phase estimates. The weights of the two sets of factors sum to t and 1−t. No claim is made that the grade has probability ≤d after a radius test. All main mask schedules and grade-independent residual and exception charges still need the ledger in mixedpair. In particular a new image threshold chosen as a function of the band must be paid as a separate exception or certified independently of that choice.

If α=0 and using only M>a, the one-pair table alone gives J without the band calculation. The η cost can be optimized independently for each such application. More generally, if the only retained variable is the arbitrary subprobability weight ψ(H), use exactly the same norm inequality. The two hypotheses on B A can be replaced by the single inequality ∫ψ J ≤ (∫ J^(1/γ))^γ at every fixed e for all nonnegative J. With γ=1 one just needs ψ≤1, which recovers the unrestricted nctail law.
