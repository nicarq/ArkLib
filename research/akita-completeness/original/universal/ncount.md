# Excess above a radius and weighted counts under the weak lift

Use nquart.md on the actual original histories through L1 under the weak lift at a fixed returned root proposal, either mean-donor assignment and a single prospective L2 tuple before its selection. The estimate applies to any further restriction or submeasure, without charging that restriction here. Use N_j for the norm at pair k=171(j−2) modulo 512. Let a_j=4,1.5,.75 respectively for j in [0,80),[80,240),[240,512). Put

    S = Σ_j a_j (N_j²−9000²)₊,      C(t) = Σ_j a_j 1{N_j>t}.

Use ncount.py including ncvar.py, with nquart's paths and checks. It proves the following lower bounds for −log₂ of the unnormalized prospective probability. All earlier comparison charges are included. Use the L2 stopping factor separately. Neither later L3 masks nor a new conditioning on L2 passage appear. In particular the radius estimates do not suppose independent columns.

    s in billions        20    25    30    35    40    45    50    55    60
    S>s               30.50 33.04 35.21 37.50 39.67 42.14 44.14 46.21 48.46

    s in billions        70    80   100   120   140   160   180   200
    S>s               52.64 57.13 65.02 70.85 73.69 75.77 77.53 81.37

    t    C(t)>100   >200    >300    >400    >500    >600
    10000   17.86   19.84   20.86   22.27   25.53   28.31
    12000   32.86   34.86   36.54   37.54   40.61   43.60
    14000   48.86   50.86   52.54   53.54   56.95   60.50
    16000   65.86   67.86   69.69   70.86   74.50   78.06

These do not reach 100 bits at 35 billion.

## A capped one-pair excess

Retain the common positive earlier comparison normalized by 1.10 as in ncurvejoint, intersecting all the weights used for the 512 pair laws in nquart, including the marginal compression and opening changes of ntiny. For O₁ row 65 remove the Boolean branch charged at 2⁻¹²⁶. These weights are imposed on the dominating earlier variables, before the fresh prospective L2 tuple. In bounding a single test moment keep just its needed restrictions. The marginal integral at each unrestricted L1 point is then bounded as in ncurve and nquart. No independent substitution on one marginal is required to leave any other marginal fixed. For a comparison on the original probability remove the earlier failures on bounded tests as in those notes.

Remove Nmax>20000 at the 97.43-bit price of nquart. Together with all earlier local exceptions, including at most 512 times 2⁻¹²⁶ and the old 2⁻¹⁶⁸ costs, allow 2⁻⁹⁶ on the original measure. For a pair at its actual endpoint write b for its E energy divided by 224r as in ncurve. Use the first upper knot in the ordered list B of ncvar. At that knot and any n=9000,9250,…,16000 the script bounds the integral of

    min(319000000,(N_j²−n²)₊)

on the normalized comparison at this fixed endpoint. The passage from a mask probability bound to the new integral changes only the last step. For every y≥0 and integer p≥1,

    (y−n²)₊ ≤ n² (p−1)^(p−1) p^(−p) (y/n²)^p,

with 0⁰=1. This follows by optimizing the ratio to the power, including the limiting case p=1. Apply the paired radial numerator of npairmom at the chosen order p. The proxy prefactor appears once on that term only. Use the deterministic truncation as the alternative bound. Thus the same positive maximum Y of nquart gives the same ratio subdivision with 319000000 replacing one in its cap and overflow. Multiplication by 1.04 gives the desired bound. Each entry is rounded upwards in units 2⁻¹⁶⁰. Floating point selects p only.

## A bound for every event at once

Fix the unrestricted endpoint. For any event of normalized mass at least 2⁻ᑫ on the retained comparison, q=1,…,112, let M_{k,b,n} be the previous upper integral. On the event where every radius is at most 20000, its conditional mean of the excess at k is bounded by

    v_{k,b}(q) = min(319000000, min_n [n²−9000² + 2^q M_{k,b,n}]).

Here the event itself is contained in the retained set where the cap holds. This is an upper bound for every choice of the event, including one reading all the masks. Similarly for C(t) use the bound

    min(1,min_{n<t} 2^q M_{k,b,n}/(t²−n²))

on the conditional probability at k. The script rounds each up in integer units for the excess, units 10⁻⁸ for the count. The preceding estimates do not require choosing one shared n or one shared radial proxy.

Let w_k=4a_j and W=Σ_k w_k. They are integers. If the weighted endpoint sum Σ_k w_k b_k≤m, an upper bound for four times the conditional mean of the statistic (in the code's units) is

    min_β [β m + Σ_k w_k max_i(v_{k,B_i}(q)−β B_{i−1})],

where B₀=0 and β=0,25000,…,5000000. Indeed b_k lies above the preceding knot and the prices use the next upper knot. Add up those affine upper bounds. The count calculation coalesces pairs with identical layouts using co. Whenever this conditional ceiling is no larger than four times the threshold, the event of exceeding it has normalized mass at most 2⁻ᑫ at that point, by applying the inequality to that event itself.

## Averaging the endpoint

The E cells at any k consist of its four early openings plus opening 64 for the first 32 values. They form full groups of 32 digits when k is partitioned into blocks [32g,32g+32). The same opening rows occur throughout a block with the same r there. At a fixed row of the block and a fixed logical coordinate, those 32 digits are exactly the decomposition of one extension value. Use the unrestricted L1 point. Drop the vanishing-slope union of nweighted over 65 openings, of mass at most 65·128·11/Q with Q=(2³²−99)⁴. Each remaining nonconstant lane separately has the upper comparison to 32 independent digits at density η⁴, where η=2³²/(2³²−99). A constant lane has each digit square at most 16 and is dominated on positive exponential moments by Jensen.

Bound the moment of Σ w_k b_k/W first by Jensen within each block on its r·128 contributions with weights given by packing weight divided by 224r. Combine blocks by Hölder with exponents reciprocal to their weight fractions. Equivalently take Hölder over all lanes at once. With M_g the sum of w in the block, the natural log bound at slope v is

    Σ_g (M_g/W) Σ_{k in g} logd(v w_k/M_g) + .001.

The last term covers η⁴. No pointwise statement conditional on any other test is used. Consequently marks(m) is a ceiling on Σ w_k b_k with failure at most 2⁻ᵐ on the remaining submeasure, using a deterministic upper bound at m=107. Use the first successful m and apply the conditional estimate with the best available q, or the trivial bound if none. These costs are nondecreasing in m, so summation by parts uses the dominating probabilities 2⁻ᵐ through 106 and 2⁻¹⁰⁶ at the final index. This gives y divided by 2^(112+108) in the script. Add the vanishing-slope cost, multiply by 1.10 and include the earlier errors as stated. All estimates use the same prospective law and allow restrictions without recalculating the envelope under a conditional distribution.
