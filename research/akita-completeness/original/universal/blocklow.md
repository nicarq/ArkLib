# A realized tail from the earlier low cells and late raw products together

Fix the original Challenge.lean input, ordinary query and a passing root proposal before setup. Use the fresh submeasure of universal/outputlaw.md through L1 success and one prospective L2 proposal, with the integer extension of D in universal/weighted40.md. The estimates also hold on intersecting with L2 passage. No native lift or joint rank condition is required.

On all 1024 physical cells p let X = Dₚ−4816. For N or more active native blocks, each column below bounds respectively mean X, RMS X, and the fourth root of mean X⁴. Each bound has failure mass at most 64·1.001·2⁻¹⁴⁸ + 2⁻³⁰⁰⁰⁰. The bounds average the actual draw. At a physical column j the low cells are p=171j mod 512 and p+512. For a bound u in any column, 2u bounds that statistic of their sum over j by convexity. This removes an estimate of D on this scale, including when some cohorts have no direct products. The remaining middle planes and T₂ prices and their joint occurrence with large D are open. This is a written argument with a separate integer checker.

    N     mean    RMS   fourth
    640   4958   6282   7619
    768   3799   5125   6809
    840   2992   4098   5891
    880   2815   3934   5808
    904   2774   3907   5801
    930   2022   2427   3624
    960   1895   2222   3392
   1000   1819   2131   3318
   1024   1801   2111   3304

## A block of sixteen cells

For 0≤k<64 use p=16k,…,16k+15. Take l late products T₁[t] with 65≤t≤108 in the cohort ((k−28) mod 64) div 8, each containing a whole active T₀ packet in the X₁ multiplier. Choose r of the four c in [0,256) with 3c=k mod 64. Require at least m active raw slots in each chosen c, counting tops, as in universal/fromsource.md. Use r=2 or 4 and m even. Also allow either source to be absent. All choices precede setup. Some block bounds, each at 1.001·2⁻¹⁴⁸ plus the common rank exclusion, are

    l   m    r    mean   RMS   fourth
    0   28   4    6246   6454   7088
    1   24   2    4624   5071   5809
    2    4   2    6481   6827   7245
    2   16   2    2685   3111   4068
    4   24   4    1919   2251   3401

One late product and any one specified active T₀ product admit a joint upper comparison. Follow universal/marginal.md observing the touching native products and this extra one. On either sign with rank s≥1 among the whole active packets, the observed span has dimension at most s+3. Failure forces a short row in this span, hence costs at most 8^(2048(s+3)) q^(−1024(s+1)), q=2³²−99, by the same recomposition and short sign injectivity. The sum over both signs, 44 rows and 1024 choices is below 2⁻³⁰⁰⁰⁰. On passing leaves integrate the uniform late product, then forget the leaf test to use the one uniform T₀. Use one common good submeasure for the argument. The grid cost for both products together is at most ρ⁴⁰⁹⁶<1.001 with ρ=2³²/q.

## Price of a character on the block

Use R=(ℤ/16)[X]/(X¹²⁸+1) and α=1+X as in universal/valuation.md. Set

    j=max(0,416−minₚ valuation(ξₚ))

for the 16 frequency vectors, assigning the zero element valuation 512. Let P_b(j)=2^−cost(b,j) using universal/dyadic.py, an upper bound for a sum of b independent masks to have valuation ≥j, with P₀=1 and P_b(j)=1 at j≤0. All costs are for the actual sampler.

At fixed X₂ take absolute values of the prospective L2 mask characteristics, dropping unchosen rows. Each chosen product and each chosen c uses its own mask throughout these 16 cells by the layout in universal/mask.md and universal/sourcebias.md. Use arithmetic-geometric mean separately on the two lists. This leaves one absolute late characteristic to power l and one earlier characteristic to power r. The latter is nonnegative by evenness. Drop L1 passage now and use the actual L1 response modulo 16 throughout that earlier row.

For even l, the single late factor on its digit grid costs at most P_l(j). Indeed its power uses one sum of l masks, and orthogonality forces its product with each ξₚ, up to adjoint, to annihilate the packed subgroup containing α⁹⁶R. For odd l take the geometric mean of the adjacent even bounds by Cauchy. Write L(j) for this cost.

For the earlier row expand its r-th power using a sum K of r independent L2 masks. The pullback η to the 2048-letter L1 response in c has cells packᵀ Kᵀ ξₚ. For it to be divisible by 4 it is necessary that 4η=0, hence K has valuation ≥j−256 when j>256. Divisibility by 8 similarly costs P_r(j−128).

At fixed K and setup average L1 masks first, retaining m active raw slots in modulus. By arithmetic-geometric mean use one absolute L1 mask characteristic to power m. It depends only on one active T₀. The absolute late factor remains unchanged in this step since it precedes L1 masks. Both factors are nonnegative, so we may now apply the joint comparison above and multiply their grid bounds. No joint statement across the different terms of either arithmetic mean is needed.

For η of order 16 or 8 a bound for this earlier m-th power is

    B = 2¹⁶ max(lazy(m/2), P_m(256)),

using lazy from universal/fromsource.py. For order 4 use P_m(128), and for order 2 or zero use one. To see this, take any one stride lane of highest order. After dividing by the common power of two the lane frequency has an odd entry. It now has up to 128 sites, hence valuation at most 127. The raw lane is independent of the other lanes and has density ≤2¹⁶ on the grid modulo eight, and is uniform modulo four, by the top digit calculation of fromsource. Apply density only on nonnegative powers. At order 16 first use Cauchy on the support average exactly as in fromsource. The squared cosines give a sum of m/2 lazy masks modulo eight. Orthogonality forces valuation at least 384−127=257, in particular zero modulo four, priced by lazy. At order eight expand the original even power using m ordinary masks and the same valuation requirement. At order four the requirement is at least 256−127=129. Other lanes supply only phases of modulus one.

Consequently the characteristic price before density is

    L(j) min(1, B + P_m(128) P_r(j−256) + P_r(j−128)).

Omit the second factor if r=0. This conclusion bounds the mask-averaged expression after dropping passage on the nonnegative powers. It does not require any characteristic estimate conditional on a passing proposal.

## From frequencies to moments

Use (Σₚ(2Xₚ)^d)^i for d=1,2,4 and id even. Its translated test has nonnegative spectrum by universal/dyadic.md. The Fourier mass on j≤t equals its average over sixteen independent samples from α^(96+t)R, by the annihilator formula. For the cutoffs in CUTS this subgroup has the exact shared-parity form of dyadic, so the average is stats(*subgroup(t),16,d)[i]. Consecutive differences give the bin masses. Multiply by the price at the smallest j in each bin, using 708/1000≥1/√2 when needed, then sum. The checker validates Markov's inequality by integers at the trial power chosen with floating point. The deterministic cap 9520 is always allowed.

## Counting missing inputs

There are 44 raw slots in each c. They use rows 66…109 for c<128 and 65…108 otherwise. The late product indices always run from 65 to 108.

Call a late row lost if it contains no whole active native packet. There are 44 candidate rows with counts 5,6,6,6,6,5,5,5 by cohort. Each lost row forces at least 22 inactive whole packets except row 65 which forces 11. These packets are disjoint. Thus at h lost rows the remaining inactive packets number at most M=1024−N−max(0,22h−11). Skip negative M.

In a block charge one raw loss per lost row in each c, then let y count the occurrences of the remaining inactive packets in the four columns. Each packet has eleven consecutive slots, hence at most one occurrence in that block. So y≤min(M,176) and Σy≤11M. The r-th largest count among the four c is at least 44−h−floor(y/(5−r)). Use the best available block bound raised to d, called f(l,y). At any nonnegative integer rate λ charge max_y(f(l,y)−λy) in each block plus 11λM overall. All eight blocks of one cohort have the same l. A dynamic program maximizes this sum over lost counts per cohort summing to h. The checker chooses a trial rate for each h and takes the largest resulting price. No optimality of the rate is required. Divide by 64 and take the d-th root.

## The 904 identical active products of universal/sourcebias.md

The missing cohort here has l=0. The following stronger estimate works on **every** block of that example, even ignoring every late product. Mean deviation ≤3173, RMS ≤3522, fourth root ≤4695. Pair the four c in increasing order into two consecutive pairs. At the L2 step replace the four-characteristic product by the average of the two pair products of squares. This uses two independent sums of two masks on the selected pair.

For each such c pair the checker finds fourteen disjoint pairs of L1 mask rows. Within each row pair, all four raw slots use disjoint groups of 256 words of the single common active T₀ product. Indeed slot u reads groups floor(8u/11) through floor((8u+7)/11). Keep these 28 rows in the L1 comparison and use arithmetic-geometric mean over the fourteen pairs. Each summand has two row factors to power 14, independent on that one T₀ grid. For each use a highest-order lane of the higher-order pullback of the two c, keeping the other c as a translation. This squares B and P_m(128) at m=14. A low-order requirement applies to both pullbacks and hence squares both P_r costs at r=2. The resulting price is charge(0,14,2,2). No rank exclusion is needed on this last estimate.

Run `python3 -B blocklow.py` here with assertions enabled, after [the direct estimates](fromsource.md) and [the subgroup moment calculation](dyadic.md).
