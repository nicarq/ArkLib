# Sixteen classes and direct prices on the planes

For any fixed admitted input and ordinary query whose two root ranks sum to at least **2010**, the probability of reaching L3 and exhausting its 4,096 attempts is at most **.003418203**. This allows the two deficits from 1024 to sum to $\Delta\le38$. All placements within that total are allowed. The original [ideal shared experiment](../../historymass/README.md#experiment), [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94), all six radix-eight slots, setup addresses, masks, openings, thresholds, stops and first-success rules remain fixed. The unrestricted probability is still open.

| Cap on $\Delta$ | Bound with $\delta_9\le25$ | Bound with $\delta_9\ge26$ | Joint upper bound for all placements |
|---:|---:|---:|---:|
| 15 | .000878966 | — | .000878966 |
| 19 | .000899980 | — | .000899980 |
| 20 | .001059803 | — | .001059803 |
| 25 | .001128309 | — | .001128309 |
| 32 | .001239447 | .002295449 | .002295449 |
| 36 | .001777421 | .002956405 | .002956405 |
| 38 | .002340740 | .003418203 | .003418203 |

The local deficit $\delta_9$ is for the 128 labels of block 9. It is determined before the setup. **Each input uses one column of the table**, so the maximum suffices.

## New comparisons

1. [Localize the fourth differences](digits.md) using two scales of steps. The upper digits allow direct counts with the signed number of wraps. With three independent equations the new cost is .540 bits per equation, up from .335.
2. [Use sixteen residue classes](rows.md) along with the earlier eight. The actual stride is sixteen. The average loss in scalar observations for the new combination is one eighth of the full deficit plus observation cost. The calculation uses all 128 labels of a block.
3. [Preserve all ordinary B0 products by substitution](common.md) except on a charged event. Dividing the setup variations chunk by chunk avoids the guessed evaluation in block 15. In block 29 the relative weights of two outer points allow a separate estimate on each point pair. These opening bounds allow $\Delta\le40$.
4. Pay for a weak comparison by a polynomial on each doubled half of each digit plane. This only needs an exponent of 29 in the weakest retained case.

## Weight and price calculation

Use the [same 198 assignments](../bridge/comparison.md), the additional 72 response images and the 30 images in blocks 14, 15 and 29. Keep [the two supporting polynomials](../overlap/price.md#two-polynomials) and [the same coefficients](../population/prices.md). For $\delta_9\le25$ use case I of that calculation, with $\alpha=.795$, $\ell=.655$, center $c=.600$ and no omission. Otherwise use case IV with $\alpha=.755$, $\ell=.850$, $c=.734$, omitting the two lowest tiers of block 9 as in [the new order](rows.md#combining-different-target-orders). This is a choice of analytic price for the existing columns. Each of these images remains present in the proof.

The [partner inequality](../overlap/price.md#the-new-column-payments) holds for any two positions in block 9. It charges two additional copies of each other image in those columns. The [physical check](../coverage/partners.py) puts the companion response positions in blocks 2 or 3. These have local deficit at most $38-26=12$, since their labels are disjoint from those of block 9. The [rate table](lane_rates.log) gives direct prices throughout that range. The companion block 15 and 29 comparisons each have at least 95 bits. Therefore [the previous companion calculation](../coverage/partners.md#the-companions) applies, with weight $4000000/k$ per extra copy and at most sixteen copies.

Start at denominator 779460356 and use [the earlier class increments](../affine/price.md#weights-and-losses) for splits. For tiers below 143 cap the exponent at 85, and add these further units per split.

| Exponent | 29–35 | 36–42 | 43–49 | 50–63 | 64–79 | 80–85 | 143 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Additional millions | 122 | 80 | 45 | 38 | 14 | 7 | 0 |

Tier 201 needs no split. Use the [cycle maximum and distinct physical assignments](../localsteps/README.md#joint-pricing) separately for the weight increase and the positive price increase. An actual local deficit cannot exceed the number of omitted basis labels meeting that block, summed over the two fields. When omitting in block 9 truncate the other local bounds outside blocks 8–10 at the cap minus 26 by disjointness. In the first case truncate the bound in block 9 at 25. Take running maxima as before. In the second case use all ten positions of 9 in the base allowance but skip the first two when pricing increases. The assigned updates for the rest use the weakest necessary tiers, with no assumption on their physical classes beyond the block multiplicities.

For exponent at least 50 use [the previous half prices](../overlap/price.md). For exponents 29–49 the new calculation follows.

### A polynomial for one plane

Write w for the full weight of an image in class i, m for $m_i$, and $\nu$ for its prior reference. Let $b_i(E)$ be its actual tariff in ordinary units. At each integer $0\le E\le14336$ form the maximum over the same 31 lines of
$$
 f(E)=\max_{s,t}\left[w(t+s\alpha c)+s\alpha\frac{b_i(E)-\nu}{64m}\right].
$$
The maximum includes zero. For $x=(E-4816)/400$ take
$$
 H_j(x)=a+b x+d_j x^j,\qquad j\in\{4,6\}.
$$
At 4816 choose an active line. Use $a=f(4816)$ plus $10^{-5}w$ rounded up on the common denominator of the lines as functions of tariff integers. Use for b that line's difference in value between 5016 and 4616. Set $d_j$ to the maximum of zero and $(f(E)-a-bx)/x^j$ over the other energies. Thus $H_j$ is convex on the real line and majorizes the required values on the complete integer grid. [plane_prices.py](plane_prices.py) checks the inequality again by integer products.

The image contributes $1/8$ of the sum of these line prices before taking the maximum separately at each plane. For each plane E is the average of the two doubled energies on its halves. By convexity the mean of $H_j$ at those doubled energies dominates $f(E)$. Each of these sixteen tests is nonnegative on the field grid. Their average covers the contribution at the same active supporting line used on all other images. Each involves only a single half, so [every nonconstant character used has both components active](../deficit/README.md#two-half-tests-on-a-single-image).

Let $M_j$ be the jth moment of x for a doubled half on the independent digit grid. This uses the [half-energy counts](../bridge/groups.py) with total mass $2^{256}$. Let $N_j$ be the average of the jth powers of the eight [plane Fourier bounds](../centered/pricing.md#the-two-fourier-estimates), which are unchanged when doubling the half weights. At exponent z the total payment, before the usual subtraction of $wP(0)$, is at most
$$
 1.000421\min_{j=4,6}
 \left[\rho_{128}(a+bM_1+d_jM_j)
       +2^{-z}(|a|+|b|N_1+d_jN_j)\right].
$$
Here $\rho_{128}=q/(q-128\cdot99)$. The linear term uses $M_1=0$. Either calculation holds on its own, so the lower cost is available. No product law among the half tests or planes is used.

## Integration and checks

[The fee ledger](plane_prices.log) gives the maximum price increases after the base costs. Retain the earlier direct Fourier loss for 72 positions, the ten comparisons apiece at exponents 96, 100, 96 and a further
$$
 1.000421(60\cdot2^{-100}+10\cdot2^{-28})
$$
for all B0 and last-block exclusions. Keep [the response charges](../population/choices.log) through 19 and through 47 as applicable. In the worst case the image fee Y is at most .002294329 and the response fee X is at most .001089228. The [finite sampling inequality](../population/prices.md) gives
$$
 \Pr[H_3]\le 2307/10^9+(200/199)(1/65536+X+Y)\le.003418203.
$$

Run `bash pooledcost/check.sh --kernel` from [the research directory](../../README.md). The scripts recompute the upper-digit counts, class determinants, rank budgets, common costs and final price tables. [TruncatedFaces](../pool/modules/TruncatedFaces.lean) and [SixteenLanes](../pool/modules/SixteenLanes.lean) check the face duplication, endpoint, budget and selected numerical implications. [TruncatedChunks](../pool/modules/TruncatedChunks.lean) and [PairClasses](../pool/modules/PairClasses.lean) check the abstract dimension and pair restrictions used here. The physical identifications and the full probability proof still depend on the written arguments and finite calculations.
