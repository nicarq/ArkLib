# At least one image from every late raw row at arbitrary native rank

Use the unmodified setup and [Stock.foldParts](../StockFold.lean), before imposing L1 or L2 passage. Fix **any** input and query and a returned root proposal. For each X₂ source r=23,…,28 one can select a band b by the input and returned root proposal alone such that the image Y₂(r,b) either vanishes structurally or has a uniform field upper comparison. The six comparisons are separate, with a common removal below **2⁻³¹⁹**. They apply to the original reached submeasure, dropping the later stopping indicators. They retain no other images. No setup rank test is needed. In all cases except one narrow range with no ordinary middle product the band can be high (b=4,…,9). A quantitative version below permits any band with sufficiently small deficiency, as a separate comparison. Use [everyraw.py](everyraw.py) with assertions enabled.

Write P for the first 256 big setup slots, E for the rest. Use [ten.md](ten.md)'s nine T₁ products, indexed by I starting at 4+8(r−16), and write Y_t for them. Their seven middle entries are fully visible in X₂[r], the two endpoints contribute one half each. For t let G_t be the native indices 0≤g<1024 whose intervals [16768+11g,16779+11g) meet [256t,256(t+1)), and W_t those contained in that interval. Write G for their union over G_t. The row is structural when every native row in G is zero and all fixed multiplier entries are zero. Only r=23 can have fixed entries. They precede slot 16768 in X₁.

Write a(J) for the sum of the two big sign ranks of the native map on indices J restricted to E, and put A=a(G). Write Q for the corresponding rank sum on G using the whole tape. The sign fields have degree 1024 and q=2³²−99. In particular one rank on a single sign supplies over 32767 bits. Put T=T₀[G].

## How many halves suffice

On each high band b use d_b equal to the sum of sign rank losses when deleting that band from E for T. Then Σ_b d_b≤A by disjoint support of the row combinations confined to individual bands. At fixed T and P, X₂[r] is fixed. The possible increments on b, with arbitrary compensation elsewhere in E, form a big submodule of codimension d_b summed over signs. Its annihilator is fixed independently of T and P.

Suppose on the earlier prior the probability of any specified array X₂[r] is bounded by q^(−1024h) on a common good submeasure. If d_b≤8h−1 the full output on b is fresh except for that removal and a further 2⁻²⁰⁰⁰. Indeed a failed output functional puts its pulled-back coefficient array in the annihilator. At fixed functional with only one small sign active the number of possible raw arrays is ≤2^(4096d_b) by the pure-sign count of [strip15.md](strip15.md). There are at most 2q⁶⁴ such functionals. Specifically the intersection of the annihilator with the pure small sign has dimension at most 512d_b, by taking determining big positions on each big sign. Each such position combines its two sets of eight small cells with coefficient ±ι, ι²=−1, preserving the small sign. Inverting the pairing and the small-sign packing transform of [repeatfive.md](repeatfive.md) leaves at most 256 choices per scalar pivot. Each projected pair determines both short digits.

If both signs are active, project instead to the big sign of smaller codimension. The count is ≤2^(8192 floor(d_b/2)) as in [lowbands.md](lowbands.md), with ≤q¹²⁸ functionals. The big projection combines pairs of cells eight apart. The same invertible pairing and packing apply to both, so it determines the logical pairs x±ιy with 256 choices per scalar pivot. This sharpening when d_b is odd matters. Multiplying the two counts by the array mass bound gives the price checked in the script. Thus it suffices that A<48h for the minimum-loss high band. The same count works on a low band with a T-dependent annihilator if the array bound is conditional on T and the codimension meets the same threshold.

## Increasing the entropy one reading at a time

Call a product ordinary here if it has a nonzero fixed row without active native contributors, an active whole native row, two active partial rows or an active partial of length at least two. By [marginal.md](marginal.md) such a product has a uniform upper comparison on the prior outside the common earlier exclusion below 2⁻³²⁰. Start with an ordinary middle product if there is one. It gives h=2. Suppose K⊂I has been used with k=|K|. Write J=⋃_{i∈K}G_i and g=a(J). For an unused t set

    u=a(J∪W_t)−g,
    n=|J∪G_t|+k.

If

    32767u − 6144(n−ceil((u+g)/2)) ≥ 500,

one can append t gaining at least one more half, at cost 2⁻⁵⁰⁰.

Indeed at fixed T₀[J∪G_t] and all previous whole Y_i the remaining setup directions are linear. Choose the big sign on which the rank of the exterior native rows on this union is largest, hence at least ceil((u+g)/2). The annihilator of the projected directions in P has dimension over that sign field at most n−ceil((u+g)/2), because exterior increments can compensate that many independent equations and the previous products cost at most k. The annihilator depends only on T₀[J]. If the new product is not free on that sign, its multiplier on P belongs to this space. Each projected big slot of the multiplier determines the full short slot by the sum-of-squares argument of marginal.md. Taking determining positions gives at most 2^(6144(n−ceil((u+g)/2))) possible rows. This price is taken at fixed T₀[J] **before** imposing the other observations. Each such row determines T₀[W_t] by digit recomposition. Their conditional scalar rank is at least 1024u since the variation on E alone already gives that rank gain.

On successful leaves either visible half is uniform by the single free sign, which alone determines all variations in its half. Thus a prescribed visible segment costs at most q⁻¹⁰²⁴. Multiply these bounds in reverse order, discarding each last good indicator after using its implication. Earlier indicators and readings are determined by the retained T₀[J] and the earlier products. No conditional entropy after observing the entire native array has been assumed here.

## Why the procedure cannot stop too early

Use h=k+1. When A<48h stop. Otherwise, if no extension were possible, bound each u by the largest integer in [0,50] failing the extension inequality. Then

    A ≤ g + Σ_{t∉K} u + 2 |G ∖ (J ∪ ⋃_{t∉K} W_t)|

by submodularity and the two-sign cost of any untreated row. For k=2,…,8 the maxima of this bound over the six geometries, sets K containing a middle entry and 0≤g≤2|J| are 138,180,222,263,304,344,383, all strictly smaller than 48(k+1). With nine entries A≤422 suffices.

At k=1 choose as first entry the ordinary middle one minimizing the worst bound over g. Every middle index has worst bound ≤96, and each geometry has at least one with bound strictly below 96. Equality at A=96 would require u≥4 for **each** unused t by the same enumeration, so all seven middle entries would have active whole contributors. The minimizing choice then has bound strictly below 96, a contradiction. The enumeration uses the exact offsets of the eleven-slot intervals.

## No ordinary middle entry

All inner native intervals meeting the seven middle rows in two or more slots must be inactive. Indeed if split across two middle rows the longer piece has length at least six. For row 23 this leaves at most 23 active native indices, all in the last endpoint, so A≤46. If any endpoint is ordinary take its h=1. Otherwise any nonstructural contribution would have to be a single partial slot at an endpoint, impossible at t=60,68. In the remainder suppose r=24,…,28. These five geometries leave at most 48 possibly active native rows, at most 24 on each endpoint and at most three possibly active T₁ products in the entire window. At most 26 of these native indices lie outside either endpoint's whole set. The script verifies these counts.

* For A<48 one ordinary endpoint supplies h=1. If neither endpoint is ordinary, at most two active packets occur, so A≤4 and the minimum high loss is zero. On a nonstructural row some visible 128 words of an active product have a uniform upper comparison by the partial case of marginal.md. Thus the row is nonzero except on additional mass at most q⁻¹²⁸. One nonzero packed short cell is a unit, giving the comparison at zero loss.
* For A≥48 and Q≤53 use a **low** band. At fixed T the loss on P is Q−A≤5 over both signs. Choose the low band of smallest loss after compensating on the other low bands, so that at most one rank is lost there. This choice is fixed by the native matrix. Impose all the active Y_t as well, costing at most six more ranks. The resulting annihilator on the chosen band is fixed by T and d≤7. To price the array before imposing Y_t, one endpoint has at least 24 native ranks across signs and hence at least 20 on its whole set. Its multiplier on P fails to give a free sign through T only if in a fixed sign span of dimension ≤5. Count as above with 32767·20−6144·5>500. On the other leaves the endpoint gives h=1 conditionally on T, as required.
* For 48≤A<96 and Q≥54 both endpoints have active whole contributors. Use the first one's ordinary marginal and then the second one's free sign through T and the first reading. For this second test the new whole rank gain on the full tape is at least Q−52, since excluding its whole set leaves at most 26 native indices. The projected loss through T and the first product on P is at most Q−A+1. The same counting proof works with 32767(Q−52)−6144(Q−48+1)>500. Now h=2 suffices.

Finally A=96 forces Q=96. In this case all six high products admit one joint comparison. Hold T and the entire exterior E, and hold the other eight Y readings. The first endpoint is free on both signs on the remaining directions except on mass ≤2·2⁻⁵⁰⁰. Indeed the projected loss per sign from the active native equations and peers is ≤48+8. To price the multiplier condition first hold only the native readings outside its whole set, which determine all peer multipliers. Its whole set gives at least 96−52=44 new native ranks. The count is 32767·44−6144·56>500 as before.

At fixed data on these successful leaves the visible endpoint words are uniform on q¹⁰²⁴ possibilities. Their contribution to the six outputs is a linear hash of their **packed digits** using the six exterior bands, followed by a translation depending on the fixed data. Its variation from uniform is unaffected by this translation. Average the nonnegative variation bound over the original exterior marginal, dropping any good indicators. For two distinct visible word arrays some differing packed cell is a unit by the short-difference argument. Thus over the uniform exterior their six hashes collide with probability q⁻⁷⁶⁸. By Cauchy–Schwarz and the collision formula the average variation is ≤q^((768−1024)/2). This step does not presume that the keys are uniform given the readings. Trim the excess over uniform on the image marginal and lift the trimming proportionally to its fibers, as in [residue29.md](residue29.md).

The costs beyond marginal.md are bounded by 6·(10·2⁻⁵⁰⁰+2⁻²⁰⁰⁰+2⁻³⁰⁰⁰), including the partial and hash alternatives. Removing the union for the six comparisons gives the stated common charge. All formulas on these raw rows precede selection, so there is no proposal multiplier.

## Larger fixed lists when more rank information is available

A set B of high bands can be used jointly with the same entropy proof. For each b∈B let c_b be the summed rank gained on adding b to E with **all** B bands removed. Require c_b≤8h−1. Test each output by directions preserving P,T and all other B positions. These directions now suffice simultaneously. In particular A<8h suffices for all six. The extra union over six applications of the 2⁻²⁰⁰⁰ price fits the same final bound.

A separate sufficient test for all six on any one row, including sparse or missing native packets, generalizes the last endpoint calculation. Choose t∈I, let v be the summed whole-tape rank gain of W_t over G∖W_t, and let p be the larger sign rank of the native equations on P. If

    32767v − 6144(p+8) ≥ 500,

the **whole** Y_t is free through T, E and the peers at cost ≤2·2⁻⁵⁰⁰ by the same slot count. Conditional on all these readings plus any unused half of Y_t, one visible half remains uniform. Apply the exterior collision calculation to that half. For example if p≤211 and v≥42, this supplies the joint six-band comparison. Neither test implies independence from other lists.
