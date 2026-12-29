# Three late products through an earlier measurement

**Use the [final corollary](#corollary-using-the-fixed-line-estimate)** for the strongest conclusion. At arbitrary native rank the overlap test disappears if no earlier equation is retained. A two-dimensional case persists with one earlier equation. The body first reduces to the wider set of cases stated there.

Use the fixed request, ordinary query and passing root proposal of [spacedtriple](spacedtriple.md), chosen before setup. Use its spaced word groups for the three X₁ multiplier rows A,B,C at t,t+8,t+16 with 65≤t≤92. Each row must contain an entire active native packet. Optionally retain **one fixed equation** E on the big tape, such as a nonzero earlier X₁ row. The earlier product retains its original law, uniform for such a row by short injectivity. All choices are made before setup.

For sign s let Nₛ be the span of the native rows of all packets touching A,B,C, including partial packets. Put Vₛ=Nₛ+span(E), omitting the extra term when absent. Write nₛ=dim Nₛ and eₛ=dim Vₛ−nₛ. Let Wₛ be the subspace of Vₛ supported on tape positions 0 through 255, and let zₛ=dim Vₛ−dim Wₛ, the rank outside these positions. Pad A,B,C by zeros to native width. Take any seven-column interval J in columns 0 through 255 starting at slot 0 of a raw A packet. The other rows start at slots 2 and 4 there. Include also J with three inactive packets. At least one interval contains an active packet by assumption. Let rₛ be the native rank on the three packets and gₛ=dim Wₛ[J]. Write I for the union of J and columns 3 through 252.

The comparison holds if **some** considered J fails the following test. Passing the test describes the remaining case.

1. All three packets are active and have rank one on both native signs.
2. On each sign 1≤gₛ≤dim Wₛ[I]≤1+eₛ−zₛ.
3. Every packet touching I in **any** of the three rows lies on each sign in the native span of the three J packets. If dim Wₛ[I]=1+eₛ−zₛ on any sign, include columns 1 through 254 as well.
4. For t=65 the native packets numbered 175 through 185 and 361 through 371 are all inactive.

In particular with no E every touching native row must vanish beyond the first 256 positions in a remaining case, and the active packets meeting the 254 interior columns are all unit multiples of a single native row. With E any native rank at least two on either sign on the 250 interior columns suffices. Exterior rank greater than one on either sign also suffices. This result leaves triples passing the test everywhere open.

For each qualifying triple and spaced group the joint law of the earlier product and the three selected late outputs on a common submeasure is dominated by the earlier law times three independent uniform field grids. With one choice of E per triple the common loss is below 2⁻¹⁶⁸. Allowing all 65 fixed earlier rows and omission simultaneously costs below 2⁻¹⁶². Enlarging a comparison with uniform earlier product to 32-bit grids costs below 1.001. This is a marginal statement before subsequent passage. It does not itself give a middle-energy tail estimate.

## Counting column gains

First use a J with at least one active packet. Fix a comparison sign, writing S for a basis of W stacked above A,B,C. Any linear combination of A,B,C belonging to V belongs to W because its exterior coordinates are zero. On the relation

    a A + b B + f C ∈ W,    abf ≠ 0,

rank S≤n+e−z+2 and the column span misses each of the three final coordinate axes. Scan outwards from J, first on either chosen side and then on the other. An entrance is the first column of a previously unseen packet, in reverse order on the left. The three phases 0,2,4 allow at most one entrance per column, with successive entrances on a side at least two columns apart. The fixed prefix of row 65 creates no extra entrance. Let d count the columns from an entrance through the column before the next one, clipped at the edge.

Whenever a packet increases rank over those already encountered on **either native sign**, all its first d columns increase column rank except at one [shiftcalc](shiftcalc.md) test per column. Throughout this run delete the row receiving the packet. Choose an expression for the current column from earlier ones in the smaller matrix, abstaining if impossible. Its coefficients use only fixed data and older packet readings. On the relation any such expression works in the deleted row too, since a discrepancy gives its unit axis. This predicts a linear combination of the new slots with coefficient one at the current slot. Earlier slots of the new packet enter only that combination. No packet occurs in two late rows since the rows are eight apart. The test does not fix E's product.

Each of the n−r rank increments on the comparison sign therefore costs one column plus d−1 extra. An entrance fresh only on the opposite sign costs d extra. Let L sum all these extras. Then

    rank S[J] + L ≤ r+e−z+2.                                    (1)

If a J packet increases rank on either sign over the other two, expose them first and apply the same argument on J to force rank seven, impossible in (1). Active packets are nonzero on both signs by short injectivity. If just two are active they must therefore be proportional on both signs, r=1 and rank S[J]≤4. The relation uses both with nonzero coefficients on J. The first six columns contradict [sixcolumns](sixcolumns.md) off its exceptions. One active packet was already excluded.

With three active packets each sign has rank one or rank two with every pair independent. One active digit row avoids any fixed proper subspace on J except at a single-packet test below 2⁻⁴⁷⁰⁰ as in [dualpair](dualpair.md). For g≥4 this and (1) exclude all but r=2,g=4, where a second digit row increases rank beyond five by shiftcalc using the pairwise fresh sign. For g≤3 two digit rows increase fixed rank by two except at these tests or the local six-column price. Indeed if the packets are proportional on both signs, exclude each single-row membership in W[J]. A failure of the two increments then gives proportionality modulo W[J] with nonzero slope and rank ≤g+1≤4, precisely the six-column test. Hence

    g + L ≤ r+e−z.                                               (2)

For both ranks one and g=0 on either sign, the last chain of spacedtriple applies on that sign. For unequal ranks, (2) on the rank-one sign gives g≤2. Apply [mixedtriple](mixedtriple.md) there, at price below 2⁻³³⁹. The next calculation handles both ranks two.

## Both native ranks two

Every pair is independent on both signs. The raw readings have joint dimension 16c with c=256 and uniform law on a simultaneous negacyclic-shift invariant space. Fix one sign with dim W[J]≤3. Number J from 0 through 6. Let wⱼ be column j of a basis of W[J].

A test uses k columns H, a target column t in H in digit row i, and a group y of that slot. It suffices that wₜ is spanned by the other columns of H and the fixed rank on H is ≤k−3. Except at one single-packet test and one shiftcalc test the other two digit rows increase fixed rank on H minus t by two. Thus after deleting row i, the target column is spanned by the other k−1 columns. The full-support relation forces the resulting expression to predict the target slot. Only that slot is omitted from the required data.

Use the group rank method of spacedtriple. A step (H,t,i,y,d) uses the current groups shifted by −d as its raw observation F, guesses all other required chunks at three bits per digit and adds group y+d in row i to the current groups, with indices modulo eight. For g′ equal to three times the number of guessed chunks, p predicted bits per scalar from group y and R its rank increment given F, the test costs at most

    (2³²/q)ᶜ 2^(c g′−p R).

This is on the original marginal. The predictor may abstain on inconsistent guesses. The three added groups cover a one-step simultaneous shift of the seed. Their total rank increment is at least c. Indeed the initial functionals and their successive one-word shifts grow by at least one per step until full rank, since an invariant span containing one word per packet contains all coordinates. The initial rank is at most 15c and c such shifts fit inside the seed and its one-group shift. The reverse direction uses the inverse shift. In each line the sum of (c g′+200)/p is below c. Thus one step determined by fixed ranks saves more than 200 bits before density. Only its prediction tests are needed.

Write digit strings for sets. In the first two lines use seed (01234,12345,23456).

* If 01234 spans all wⱼ, shift forward using (012345,5,2,7,0), (012346,6,1,6,0), (012346,6,0,5,0). The sum is 428/3.
* If 23456 spans all wⱼ, choose a redundant column m among 3 through 6 in that spanning set. There is one since the four columns 3 through 6 have rank at most three. Let H omit just m in J. Shift backward using (123456,1,0,0,7), (H,0,1,1,7), (H,0,2,2,7). The sum is 3093/17.
* Otherwise 01234 and 23456 have rank at most two. Their intersection 234 has rank at most one, since the two spans together give the whole fixed space and each is proper. Thus either 4 is spanned by 0123 or 2 is spanned by 3456. In the first case start from (0123,1234,0123457) and shift forward with (01234,4,2,6,0), (01234,4,1,5,0), (01234,4,0,3,1). The sum is 10492/63. In the second start from (0123456,1234,2345) and shift backward with (23456,2,0,1,6), (23456,2,1,2,6), (23456,2,2,4,5). The sum is 17454/85.

## Eliminating the first new direction

Both native ranks are now one. On either sign g≥1 and (2) leaves at most one extra gain. If g=r+e−z on either sign, (2) on that comparison sign permits no extra gain. A first entrance fresh on either sign with at least two columns left on that side has d≥2 and costs at least one extra. Scan that side first. This proves the claimed restriction on columns 1 through 254.

Otherwise both native ranks are one and g=e=1 and z=0 on both signs. Suppose a packet outside the initial native spans meets columns 3 through 252. Choose that side first. Take the first entrance increasing rank on either sign. It has at least four columns left including its first. By (2) on a suitable sign it must increase rank on **both** signs, with d=2. Indeed a gain on only one sign costs two extra on the other. Another entrance therefore occurs two columns later. It has d≥2 and cannot increase either rank since the one extra was spent. Each use of (2) selects a comparison sign solely by the fixed incidence and ranks. If a rank contradiction is available choose that sign before setup. In the remaining case choose either sign.

Call the first new raw reading x and the next y. Condition on all earlier raw readings. Then x is uniform on the whole big ring, and y=Mx+v for a fixed ring element M and known v, since y is spanned by the old readings and x on both signs. M need not be invertible. On J any two digit rows are independent modulo W[J] outside the preceding local tests. Consequently a full-support relation determines its three coefficients up to a common scalar there. Find these coefficients from the old readings, abstaining unless the projective triple is unique.

Consider the three columns starting with x's entrance. The first two increase rank. The third is in the span of all preceding columns, since another increase violates the rank budget after charging all subsequent native increments. Hence any member of W zero on the preceding columns must be zero on the third column as well. Solve the fixed-space part of the relation from these preceding columns, whose required values are determined by the normalized slopes, old readings and two x slots. At the third column only the x and y rows may be new, and both have nonzero slopes. Thus given those two x slots either of the x,y slots at this column predicts the other. This predictor uses no new slot to choose the normalized slopes or to solve for the fixed-space contribution.

In forward order use x slots 0,1 as pivots and x slot 2 against y slot 0. In reverse order use x slots 10,9 as pivots and x slot 8 against y slot 10. Predict on y using group 0 forward or 7 backward, and on x using group 2 forward or 5 backward. Compare these predictions by reflected dual rank as in sixcolumns, indexing y first. The rank identity applies even for singular M. For sets of y coordinates V and x coordinates U the rank is |U|+rank M[V,Uᶜ]. Reflecting and interchanging coordinates preserves that submatrix rank by negacyclic convolution. The affine offset does not affect ranks. Taking differences gives exactly the dualpair rank inequality. All estimates use unrestricted uniform x given old readings.

The [checker](globaltriple.py) charges three bits per required chunk, resolving overlaps by the cheaper weighted guess. The two-test factors are 18/5 forward and 85/28 backward. The better test saves over 770 bits before density, contradicting the relation off this final exception. This proves the restriction on the 250 interior columns with one retained row.

For the strengthened condition on I, all the packets touching I are now in the initial native spans. Start the outward scan with I. Two digit rows increase the fixed rank by two already on J, hence also on I by restriction. Thus (2) holds with dim W[I] replacing g and with the same initial native ranks. If this bound is saturated on either sign, scanning first on the side of any violating packet rules out a first fresh entrance with two columns left, as before. This proves the stronger interior condition. One uses only the scan corresponding to the first failing condition, known before setup.

## No inactive interval can remain

Suppose an interval has three inactive packets. If an active interval already violates any preceding condition use that witness. Otherwise choose adjacent active and inactive intervals, possible since at least one is active. Take the active one for J. Write I for columns 3 through 252 together with J, and work on a rank-one native sign. All packets touching I lie in the initial native span on this sign. Start the outward scan with I instead. Charging the remaining n−1 native increments gives rank S[I]≤1+e−z+2. Since two digit rows increase fixed rank already on J, dim W[I]≤1+e−z≤2.

Cross from the inactive interval towards the active one. The four intervening columns lie in I. The first two have only one active row, with new raw reading x. The next two use x and a second reading y. Forward these are C then B, with x slots 0,1,2,3 and y slots 0,1. Backward they are A then B, with x slots 10,9,8,7 and y slots 10,9. The fixed space on the four columns has rank at most two. If its first two columns do not have rank two, x's first two slots satisfy a nontrivial fixed linear constraint, a single-packet exception. Otherwise after normalizing the coefficient of x to one these two slots prescribe the fixed-space contribution on the two paired columns. In their order write the resulting equations as

    X₂ + λY₀ = v₂,    X₃ + λY₁ = v₃,     λ ≠ 0.

Exclude Y₀=0 by a single-packet test. If y has a fresh sign over x, these equations predict Y₁−((v₃−X₃)/(v₂−X₂))Y₀=0 from x, at shiftcalc price. Otherwise the two raw readings are fixed unit multiples. Learn λ from the first pair. The second pair gives predictions in both directions with the preceding pivots and the first pair supplied. Use group 1 forward or 6 backward in y, and 2 forward or 5 backward in x. The reflected factors are 15/13 and 21/19 respectively, both above one. This costs below 2⁻²⁵⁵ after density. It rules out an inactive interval. The crossing argument uses a single outward scan from I and the local tests at J.

## The fixed half at t=65

Use the same rank bound on I starting from any active J. In columns 5+11k through 10+11k, k=0,…,10, row A is fixed and rows B,C use slots 0 through 5 and 2 through 7 of packets 175+k and 361+k. Restrict the relation there, including the fixed row A in the fixed space of rank at most three. A single active row in the pair costs the single-packet price. With both active, a fresh sign allows prediction of a nontrivial combination of one packet's six slots after fixing the other, at shiftcalc price. Without a fresh sign these packets are related by a unit and the restricted stack has rank at most four. Use sixcolumns at offset two. As always, use just one violating k chosen before setup. Thus at most 21 inactive native packets already guarantee this comparison for t=65.

## The common submeasure

Choose a failing residual condition and its witnessing J before setup. For an outward witness scan that side first. No union over intervals or signs is necessary. The fixed triple price T in globaltriple.py is below 2⁻¹⁷⁸. It allows 264 shiftcalc tests including the at most 256 scan steps, four local six-column prices, eight single-packet tests, the rank-chain price and the boundary price. The per-pair price P from the end of sixcolumns **before** multiplying by 946 is below 2⁻¹⁷⁷ and allows retention of E.

Fix all touching native readings and E's product. On the complement of the full-support relation at least one late product varies freely on the chosen sign through its two peers by the union-of-three-proper-subspaces argument of spacedtriple. The spaced restriction uses word groups distinct modulo four and is jointly uniform on that sign. Apply the three replacement operators of spacedtriple only to the late coordinates, leaving the earlier product untouched. The reference is its original law times the three uniform late grids. Each of the three pair and three singleton comparisons has event distance ≤P by sixcolumns with E retained. The triple replacement remainder costs ≤4T as in spacedtriple. Thus the event distance is at most 4T+6P. Trim each marginal by its positive excess and take the minimum of the retained fractions for a common submeasure. The 96 groups and 66 observation choices give the stated bounds. This retains E in each separate marginal, with no simultaneous independence claim across different grids or choices of E.

## Corollary using the fixed-line estimate

The [fixed-line estimate](linecomplete.md) sharpens the preceding result. **With no E, the triple comparison always holds** under the stated complete-active-packet hypothesis. With one retained E, replace conditions 2 and 3 by the following stronger necessary conditions on a remaining case.

* On both signs, eₛ=1, zₛ=0, and gₛ=dim Wₛ[I]=2 for every J.
* Every packet touching columns 1 through 254 belongs on both signs to the span of the three packets on any one J.

Indeed after the preceding reductions every window has three active packets of rank one on both signs. If gₛ≤1 on either sign, restrict the full-support relation to this J and apply linecomplete with that fixed line. All three raw readings on J are unit multiples of a single uniform packet. No other reading is exposed for this estimate. Otherwise the original bound 2≤gₛ≤1+eₛ−zₛ forces equality throughout and the saturated version of condition 3 applies. In particular the restriction gₛ=2 precludes omission of E.

Add 2⁻¹⁷⁴ to the triple price T for this application. The same comparison and trimming now cost below 2⁻¹⁶⁵ with one choice per triple, or below 2⁻¹⁵⁹ for all 66 choices at once. This includes all triples without E and all the covered retained marginals. A remaining two-dimensional restriction with E is outside this corollary.
