# Opening cost on the earlier point

Use [rootlanes](rootlanes.md), [freepoint](freepoint.md), [maskshare](maskshare.md) and [wideproject](wideproject.md) for the L4 comparison of [dependentfour](dependentfour.md). This estimate needs no independence between opening lanes and no restriction on D. Run [openingrates.py](openingrates.py) after those checks. As in [rawlinear](rawlinear.md) apply each fresh-point estimate at fixed X₁, after dropping the unneeded screens in that upper bound. An early point transfer uses only the prescribed X₁ rows, so its point calculation also applies after the interior-opening comparison in [splitphase](splitphase.md).

Use n as in activity, r and v for the phase and high weights, and t=.2625 λ²/2 for raw magnitude λ. Write V for the square of a lane's mean over 32 digits, and Y for its mean of digit squares divided by 64. Unless noted otherwise the averaging weights for V within each opening are the diagonal weights Dᵢ/.29376 of [projectedmean](projectedmean.md). Thus the projected contribution of one opening at unit rate is at most .29376/32 times the weighted average of V. Each digit is in [−8,7]. In total there are at most n+2 nonscreened active openings, those among the first 65 and indices 65 and 109. From the first 64 select n−1 active ones, possible since at most one active row among the 65 is not there. If n≥46 select these to include every active row of indices 15 through 59. Complete any remaining empty entries with zeros. None of these choices uses the point.

## Pure scalar and phase weights

Use a=t/v² and b=t/(v(v+43r/64)) and put A=(n−1)t/v, C=2a+b. In the pure estimate transfer exactly as in freepoint, leaving total rate v(A+C) within the high exponent and that same rate in each phase exponent. In high the selected n−1 rates are now each

    (t/v)(1−r(A+C)/A).

In the phases their rates are equal and they supply the whole point weight. Thus use the smaller of the single-lane and pair estimates of rootlanes, the latter only when n≥46 and

    v(A+C) ≤ 71(t/v)(1−r(A+C)/A).

In fact then both averages meet its 71 bound. The common moment argument is v(A+C)·.29376/32. The two external weights sum to one.

For the trace moments the phase argument is 67x·.29376/32, where x is the transfer parameter of dependentfour. In each phase use just the same n−1 selected openings at equal rates. Use the pair option when n≥46. The compensator in high subtracts total rate 67rx/v from those openings. The two rate statements concern the projected opening scores themselves. Bound by the diagonal averages only after moving the indicated weights and checking positivity in each factor.

## Energy as a penalty parameter

For this paragraph let Ȳ denote the average of Y over n+2 openings including fillers, with weights wᵢ/(224(n+2)) over their lanes, wᵢ=1 on 4|i and 2 otherwise. By [Stock.pack](../StockSource.lean) these weights give the exact energy rule. On the same good set as [rawcaps](rawcaps.md) the squared mask operator of rows 12:16 of X₂ is bounded by

    min(L,L′(Ȳ)),     L=3170000000−45840000(65−n),
    L′(y)=96000000+51381000(n+2)y.

The bound L is from activity. By the quartet estimate in [suffixcap](suffixcap.md), the 43 screened openings and five early products cost at most 2(43·32+5·128)22500. For the others the squared norm costs at most 112 times physical energy, since no quartet contains its conjugates and (7/4)·64=112. Each unit of Ȳ thus costs 112·224·32·64(n+2) or less.

Take a trace trial with opening penalty P>0. Before splitting the prospective L2 masks take the actual penalty P′ defined by

    1/(1+P′)=1−P/(1+P) min(1,L′(Ȳ)/L).

It lies in (0,P] and is fixed before the donor-grid and mask steps. In particular

    min(L,L′(Ȳ))(1+1/P′)=L(1+1/P).

Hence one can retain exactly the b choice, energy and determinant bounds from maskshare using L and P. On the opening masks use the prescribed normalized density with the actual P′. Its parameters can be adaptive since the unused densities integrate to at most one at fixed earlier variables, before averaging any point or grid on the phases. No donor parameter can depend on these readings. The screened .25 price and the early grid rem may keep the old rates at P. The point transfer to the phases above is fixed across all earlier variables.

## A bound with no independent-lane assumption

Let V₀,V₁,V₂ be the respective diagonal averages of V on the selected n−1, the two remaining openings at full high rate and the opening at partial rate, in the decomposition of freepoint. For these nonnegative terms replace 1/(1+P′) by the lower bound

    f(y)=1−P L′(y)/((1+P)L).

At y=Ȳ, after the transfer, the resulting rate exponent in high is at most

    (.29376/32)/v · [
        ((n−1)t/(vf(y)+r)−67rx) V₀
      + 2t/(vf(y)) V₁
      + t/(vf(y)+43r/64) V₂ ].

In fact the actual V₀ rate is nonnegative before this enlargement by (n−1)t/(v+r)≥67rx. Also f(1)>0. Thus the exponential of this expression has a convergent series in y,V₀,V₁,V₂ with nonnegative coefficients throughout their ranges. Expand the three denominators by geometric series, checking the V₀ coefficient at zero. In particular the function is separately convex and nondecreasing.

Apply Jensen in each argument to choose one lane in its average. These choices use deterministic weights. There is no assumption on overlaps. Dummy or constant lanes may be replaced separately by independent copies of their corresponding statistics for 32 uniform letters. Indeed a constant has mean of magnitude at most 4/32 and mean of squares at most 16/32, below the corresponding uniform bounds after squaring the first. This uses the constant Boolean value in [Stock.openingEarly](../StockSource.lean) and the single nonzero digit it can produce. Jensen and monotonicity give the replacement even with all other arguments held fixed.

Of the point measure, at most 44/q⁴ must be priced at the maximum, by the four derivative exceptions of rawlinear. On the remainder each marginal is dominated by η⁴ times its uniform-letter distribution. For a product of nonnegative integer powers of the four statistics, integrate its joint upper tails. Each joint tail is at most η⁴ times the smallest of the four uniform tails. These minima are attained simultaneously on taking the four uniform quantiles at the same uniform variable. This applies also to constant powers by omitting the corresponding thresholds. Summing the nonnegative series gives the following bound, with a(y) the bracketed rate including the prefactor when all three V arguments are one,

    η⁴ E exp(a(Y) V) + (44/q⁴) exp(64a(1)).

Here Y and V are the increasing quantiles just described, so only their one-dimensional distributions enter. The checker forms both as integer convolutions, combines them from largest to smallest, and rounds Y up to multiples of 1/256. It rounds each nonnegative exponential argument up to multiples of 1/2048, using upward integer products of a certified upper bound for exp(1/2048). All three V quantiles coincide. The pure and phase moment checks use the same scalar exponential rounding.
