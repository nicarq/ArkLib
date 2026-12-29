# Keeping exterior images in the four-column low estimate

Use the original honest setup, fixed input and ordinary query with the passing root proposal fixed before setup. This extends the five-class calculation of [tiltedsource](tiltedsource.md) to actual T₂ images. The new comparison preserves two late T₁ products, up to two additional fixed observations and a list of exterior images. It requires no native rank or lift hypothesis.

For each exterior band b=4,…,9 choose at most one row r from 16,…,22. Require a nonzero fixed multiplier at some interior T₁ index

    5+8(r−16), …, 11+8(r−16).

Different bands may use different rows. The choices can depend on the input and root proposal. In the proof they can also depend on the selected physical columns. No choice can use the random setup. A chosen image is the T₂ product at (r,b), with physical tile (30+10r+b) mod 64.

Take t between 68 and 104. Each of rows t,t+4 of X₁ must contain a whole active native packet. Take F to be the outputs of at most two fixed big linear equations on the first 256 setup slots. For one prescribed list of these choices the marginal on a good submeasure is dominated by

* the original joint law of F,
* two independent uniform big products for T₁[t],T₁[t+4],
* independent uniform degree-128 products for every chosen image,

with the three parts independent. The common exception is below 2⁻¹⁵³ for the full five-class schedule of 5·4·4 late-pair and earlier-group choices and **all** 8⁶ assignments of exterior images. The proof retains no other readings. It allows arbitrary dependence between the two fixed observations.

## Consequence for the actual exponential

Use the 4+4 grade, raw or adjusted, in tiltedsource. For an active subset of size k in a tuple, choose an eligible list as above. In the residual sum ∑Tⱼ replace each selected image energy E in a selected column by the following amount, with the coefficient included.

| Coefficient of E | Remove | Add |
|---:|---:|---:|
| 1 | E | 5319 |
| 7/8 | 7E/8 | 4597 |

Several digits of one product can occur. At each tuple the list may depend on which columns are being charged in the term, even when some other columns of the tuple pay the floor. For the bad-event statement fix a choice for every nonempty subset of size at most four before setup and use these adjusted sums in the maximum defining D*. The tilted estimate (1) and the .015 bound of tiltedsource still hold. The true residual without the tilt remains open.

Indeed at fixed X₂ the chosen images precede both the L2 proposal and the L2 endpoint. In the moment proof multiply by r to the power of the total removal minus the total addition, with r=1.0061. This is a nonnegative factor throughout the absolute Fourier comparison. When using one late pair with one earlier group, retain the image list by the marginal above. Its independent expectation is at most one. For each selected plane at coefficient γ, the checker verifies

    (2³²/q)¹²⁸ (∑d r^(γd²)/16)³² (∑d r^(2γd²)/16)⁹⁶ ≤ r^addition,

summing d=−8,…,7. The distinct planes of any one product are independent on its 32-bit grid, and the field density is needed only once per product. Thus even charging the density per selected plane suffices. The same argument at degree zero gives total weighted mass at most one. All moment, Taylor and layer estimates are unchanged, including the caps imposed on the original law before using an exponential. The extra common charge fits below the .015 bound. No comparison of residuals conditional on exceptional low values is used.

With all interior nonzero counts this reaches 42 exterior products in 40 of the 64 tiles. Under the five-class sampling weights conditioned on four distinct indices, selecting the row with most occurrences per band covers on average 2.46879 planes among the four columns. About 1.78 percent of these tuples have none. This is a layout calculation, independent of admission. Already under the 4+4 count in every class, the p interval [64,192) uses interior pairs in rows 16,…,22. Its four earlier groups need at least four distinct such rows, giving at least 22 eligible tiles. This last count uses earlier groups drawn from those rows.

## Which images need to be held

Use the two big signs in [dualpair](dualpair.md). Write P for the first 256 big setup slots, E for their complement. Use the same letter E for this setup part only below. Let T be the native readings touching either of the two late multipliers, and Q the sum of their big-sign ranks on the whole tape. There are at most 50 such native rows, so Q≤100. We also use the construction with just one late multiplier, where Q≤50. All images in this proof are the original [grouped](grouped.md) products.

For a nonempty subset J of the chosen bands, collect the nine whole fixed T₁ readings feeding each of its rows. Use the union, including duplicate rows just once. Let h(J) be one plus the larger of their two sign ranks. The probability of any prescribed collection of their visible packed rows is at most q^(−1024h(J)).

To see this, the seven interior products of each row are visible in full and each endpoint contributes a half. Packing and digits recover the visible words. On the sign of larger rank, one half of each product suffices for injectivity on that sign alone. Moreover, in the kernel of the full visible map the variation of the opposite sign must vanish on every interior product, and the projection of that kernel to the opposite sign is injective. At least one interior product is nonzero and surjective on this sign by shortness. This adds at least 1024 dimensions to the larger sign contribution. In particular h(J)≥2. This count is on the earlier P marginal.

We first integrate some images while preserving P and T. The remaining set I of images will be retained through the late-product calculation by holding the entire exterior E and the fixed readings defining their rows.

When Q<16 all images integrate first. For each individual band allow directions supported there, fixing T. Its loss across both big signs is d≤15. Use [everyraw](everyraw.md)'s projected count for a nonzero small dual. For a pure small sign the count is at most 2^(4096d), with ≤2q⁶⁴ choices of dual. For both small signs it is ≤2^(8192 floor(d/2)), with ≤q¹²⁸ choices. The two estimates with h≥2 cost less than 2⁻²⁰⁰⁰ per band. These directions on disjoint bands give joint surjectivity, with no dependence on integration order. Here I is empty.

For Q≥16 start with I empty. Given I let a(I) be the sum of the sign ranks of the native equations on E with the bands in I removed. For J disjoint from I put

    d(J|I) = a(I) − a(I∪J).

If some nonempty J among the remaining chosen bands satisfies d(J|I)≥8h(J)−|J|, append J to I and repeat. Break ties in advance. For nonempty final I put h=h(I). Subadditivity of h and the telescoping rank losses give

    Q ≥ 8h−6,    2≤h≤13.                                      (3)

### Rank of all remaining images together

Allow exterior directions fixing T and the bands in I. For any nonempty J of the remaining bands the annihilator of the projected directions on J is a fixed big submodule of scalar dimension 1024d(J|I), by the rank difference formula. A failed joint test has a nonzero small dual tuple supported exactly on some J. Write d=d(J|I), s=|J|.

For this fixed tuple at most 2^(4096d) possible collections of packed rows can produce a pullback in the annihilator. Here is the argument for a mixture of pure and two-sign duals on different bands. Project the annihilator first to the bands where both small signs occur. Its dimension there is 1024k for some k≤d. On these bands the pairing is invertible and packing is invertible. Scalar pivots in the logical digits give at most 16^(1024k) possibilities. Once these are fixed, the remaining pullbacks vary in a translate of a big submodule of scalar dimension 1024(d−k). Restrict on each remaining band to the pure small sign prescribed there.

The dimension of the resulting affine intersection is at most 512(d−k). Choose determining big positions on each big sign. A projected big position combines its two halves with coefficient ±ι, where ι²=−1. The eight small cells of either half lie on the prescribed small sign, so each pivot costs at most 8·64 scalar dimensions. Different pivot bands may prescribe different signs. Invert the small pairing on that sign and use [the one-sign packing transform](repeatfive.md). Logical projected pairs x±ιy each have at most 256 possibilities and determine both short digits. This gives 256^(512(d−k)) further possibilities. This argument is the [strip15](strip15.md) pivot count on the residual affine space. One row per band ensures that no additional unknown row is being added in an individual pullback.

The union over duals on J now costs at most

    q^(128s−1024h(J)) 2^(4096d) < 2⁻⁴⁰⁰⁰,

since d≤8h(J)−s−1. The probability calculation uses the original law of P before fixing it. On good leaves the remaining images integrate jointly, preserving P,T and the exterior bands of I. This also preserves the late products, the fixed observations F and the images of I. After integrating these first images discard the corresponding good indicator. If I is empty use [threeanchors](threeanchors.md) with F, or the single-product count below. We next treat nonempty I.

## A scan starting from several intervals

Write A,B for the two length-256 multiplier rows at t,t+4. Their native packet phases differ by one. On one comparison sign take W to be the span of the native equations restricted to P, the equations for F and the fixed T₁ equations for I. Write n for the full-tape native rank on this sign. Beyond the native equations the number of independent rows used is at most

    f=h+1≤14.

Stack A,B under W to obtain S. Test the unwanted relation B−λA∈W for some nonzero λ. On this relation rank S≤n+f+1 and the column span misses both individual axes at A and B.

In the 256 positions take the disjoint intervals of length ten with A slots 0,…,9 and B slots 1,…,10 of the respective native packets. They involve different packet indices on all sides and intervals. At most four touching native indices are missing. Write R for the larger native sign rank on this collection, and ξ for a maximizing sign. Thus

    R≥ceil(Q/2)−4≥4.

Select a nonempty subcollection of m intervals, with union J, as specified below. If their native rank on the comparison sign is r, the scan of dualpair gives

    rank W[J] ≤ rank S[J] ≤ r+f+1.                           (4)

Indeed start with the union J and enlarge it by adjacent columns until all columns are included. At most one new packet enters at a step. If it raises the native rank on this sign then the stack rank increases except for one prediction at cost below 2⁻¹⁸⁷. Delete the row receiving that packet to compute a proposed column relation. The other entries and all previous columns are known from the previous readings. On the unwanted relation any discrepancy in the deleted row would produce a forbidden axis. The [adaptive slot estimate](shiftcalc.md) applies on the earlier law. This uses at most 256 predictions. The full native rank controls the scan even though W contains only the restrictions to P.

For an interval j write

    κⱼ=rank W[J]−rank W[J without j].

These are the dimensions of the subspaces supported on the individual intervals. Their sum is at most rank W[J]. On prescribing a vector's other entries in W[J], the remaining restriction to interval j lies in an affine space of dimension κⱼ whenever a completion exists.

Call an interval fresh on ξ when its two native rows gain at least one rank over all the other selected packets. Call it double when the gain is two. These names apply to the deterministic choice of intervals only.

### Two ways to rule out the relation locally

On a double interval with κ≤8, fix all other selected native packets and the B packet in this interval. The relation confines the ten A slots on the comparison sign to an affine space of dimension at most κ+1. Put μ=λ⁻¹. Solve w_out=A_out−μB_out on the other intervals, with w in W[J], and set A_local=μB_local+w_local. Besides μ there are only the κ local dimensions. Thus a nontrivial linear combination is predicted. The A packet is still fresh on ξ. The prediction costs at most 2⁻¹⁸⁷ by shiftcalc.

Often λ can be learned before using this interval. If rank W on the other intervals is less than their total length, choose a fixed nonzero annihilating combination there. Apply it to A and B. A nonzero A value gives λ. If that value is zero the B value must also be zero. When every other interval is fresh, choose one with a nonzero coefficient and one of its packets gaining rank over all other intervals. The zero condition on its row costs at most 2⁻¹⁸⁷ by shiftcalc. The predictor uses only the other intervals for that packet. No conditioning on this prediction succeeding is used.

With λ known a double interval works even at κ=9. Also **any fresh interval works at κ≤2**. If just one side is fresh after fixing the other, use the linear prediction as above. The remaining case has one free sign direction used by both packets. Hold their opposite native sign as well as the other intervals. On the free sign the two packets are related by a nonzero multiplier and translation. The comparison sign need not be this sign.

### Four-group reflection with one free sign

The first half x of one packet is uniform in 1024 scalar words. The first half y of the other is Cx+v with C invertible multiplication modulo X¹⁰²⁴−ε for ε=±ι. The two second halves are determined coordinatewise by their first halves with nonzero slopes and known translations. This follows by projecting the first and second halves to the two big signs and fixing one of them. Thus each side has four groups of 256 free coordinates, and raw group g uses free group g mod 4.

On the selected interval λ and the affine translate of the κ-dimensional space are now known. Try columns 6 and 1 in that order as pivots of the local space. Stop before the first dependent column, or after both. With m pivots, their slots on both sides determine the contribution of the affine space on each required test column below. For m<2 this is the next dependent column, and for m=2 every column is available. Prescribing the other side's slot there determines the target slot because λ≠0 and the comparison-sign projection distinguishes short arrays.

| m | Test on x, column and raw group | Test on y, column and raw group | Saving per scalar |
|---:|---|---|---:|
| 0 | 6,5 | 6,5 | 7/3 |
| 1 | 1,1 | 1,2 | 12/7 |
| 2 | 2,2 | 7,6 | 3 |

Use the [dualpair](dualpair.md) two-rank inequality with four groups per side. For targets r,s the reflection exchanges sides and maps group i to r+s−i mod 4. It preserves the complementary submatrix rank because C is multiplication modulo X¹⁰²⁴−ε. Reflect scalar row and column indices with constant 256(r+s+1)−1 and interchange them. Differences stay fixed, and reducing the indices modulo 1024 contributes invertible row and column scalings by powers of ε. Thus, for exposed groups F,G with the first target z outside F and the reflection of G disjoint from F∪{z}, the conditional target ranks sum to at least 256.

For each test price the required chunks in the m pivot slots on both sides and the opposite input slot at its test column. As in [threeanchors](threeanchors.md), on side i targeting group r, label a chunk from side a and group g by

    ((1−2i)(g−r) mod 4) + 4·1{a≠i}.

Each guessed chunk costs three bits per scalar. For the two tests with arrays v,w of these costs and predicted prices p,p′ (three per lower chunk and two for a top), guess index zero in both, and at other indices guess the smaller weighted cost while exposing the corresponding group of the other test if needed. This meets the disjointness requirement. Exposed groups also give the paired raw groups four away by the fixed affine translations. The tests cost at most the field density on 256 words times two to the negative of 256 times

    (pp′−p′v₀−pw₀−∑ᵢ₌₁⁷ min(p′vᵢ,pwᵢ))/(p+p′).

This uses the greater of two savings on the same relation, without multiplying probabilities. The checker verifies the three entries. The cost is below 2⁻²⁵⁵. All guesses use a union bound, and only the exposed groups condition the prediction. A projected target group on the second half uses an invertible affine transform on its coordinates, so the same scalar prices apply.

### Choosing the intervals

On ξ each ten-column interval supplies a subspace of rank at most two spanned by its two native rows. Use deterministic choices throughout.

* If two rank-two spaces are disjoint except for zero, take those two intervals. Both are double. By (4) the rank of W[J] is at most 4+f+1≤19. At rank 19 the relation forces A[J] into this space, and a nonzero annihilator predicts a combination of one fresh packet after holding the other interval, costing 2⁻¹⁸⁷. Thus use rank at most 18. Some κ is at most eight, or both are nine. In the latter case the restriction to the other interval has rank nine and λ can be learned first.
* Otherwise either all rank-two spaces contain a common line, or they lie in a common three-dimensional space. Indeed two distinct intersecting planes span a three-space. A third not containing their line and meeting both lies inside that space. Any further plane outside it would have to meet all three on just one line. With no rank-two space one can use any line in the full span.
* In the common-line case, select R−1 intervals giving a basis modulo that line. Each is fresh. By (3),(4) and R≥ceil(Q/2)−4, rank W[J]≤R+f+1<3(R−1). Thus some κ≤2.
* In the three-space case select one rank-two interval there, and R−3 intervals supplying independent directions modulo the space. These latter intervals each have rank one. The chosen plane is double. Here R+f+1<3(R−2)+6. Thus the double interval has κ≤8 or a remaining interval has κ≤2.

In the last two cases R+f+1<10(R−3), so the other intervals suffice to learn λ whenever needed. This proves the nonzero slope exclusion on either comparison sign. The scan order, interval choices and annihilator for learning λ are fixed by the native and fixed-row matrices. For an affine prediction with unknown λ the annihilator can depend on B and the earlier readings. Adaptive predictions after earlier readings are exactly those allowed by shiftcalc.

## Integrating the two late readings

With nonempty I choose the late row of larger combined sign rank H on its whole packets, breaking ties in advance. Both whole-packet ranks are at least two and H≥ceil((Q−8)/2) since each row has at most two partial packets. On a given sign W has dimension at most 2H+2+f. The probability of the chosen row lying in W is bounded by

    8^(2048(2H+2+f)) q^(−1024H) < 2⁻¹⁶⁰⁰⁰.

Indeed its pivot slots determine its full short row and hence all whole packets. This count is on their prior law.

Hold T, E, F and the whole fixed readings for I. The multiplier rows are fixed. On good leaves the chosen late row is free on both signs even after holding the other product, by the nonzero slope exclusion and the last count. Its product is uniform conditionally on these observations, which preserve all remaining images. Integrate it, drop its good indicators, and use the other late row on its own marginal with the output list I. The second exterior tests are functions of the fixed readings for I. The remaining membership test uses only the remaining row's native readings.

For a single late row apply the same exterior-band procedure again, using only that row's touching packets in T. It can choose a different retained subset of I. If that subset is nonempty, Q≥16 on this single-row calculation, the whole-packet rank is at least Q−4, and the membership test costs at most

    8^(2048(Q+f)) q^(−1024(Q−4)) < 2⁻¹⁶⁰⁰⁰.

If no images remain after the first integration, holding F alone in addition to the native equations costs at most 8^(2048(H+3)) q^(−1024H) on this row's own whole rank H≥2. On good leaves integrate the product. Drop the rank conditions and all unnecessary observations. In the remaining original marginal, given P, each nonzero selected image row on the remaining exterior bands gives independent uniform products. A nonzero packed row contains a unit by shortness. Exclude an accidentally zero row at its earlier P probability ≤q⁻²⁰⁴⁸. Then drop this indicator to obtain exactly the original joint law of F. The same conclusion when the initial I was empty follows directly from threeanchors and has smaller price.

Use one common good submeasure. For each choice, per sign allow 260 predictions at 2⁻¹⁸⁷ and one two-rank test at 2⁻²⁵⁵. Include four membership tests at 2⁻¹⁶⁰⁰⁰, plus two rounds of 64 image exclusions at 2⁻²⁰⁰⁰ covering the zero rows as well. For empty I, threeanchors' additional costs also fit. The union over 5·4·4·8⁶ choices costs below 2⁻¹⁵³. All tests precede the L1 proposal, so later passage indicators only restrict the measure.

Run [multiscan.py](multiscan.py) after the linked comparisons and tiltedsource. It checks the geometry, the three one-sign tests, the rank and exception inequalities, the two exponential charges and the layout calculation. The linear algebra and probability arguments are written proofs.
