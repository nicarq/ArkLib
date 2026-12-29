# Five joint late images per row for every input

In [fourbands.md](fourbands.md) one can take **five bands per row**, still using T-dependent choices and a common removal below **2⁻³¹⁹**. This gives 120 products in thirteen lists for the reached upper comparisons. Use [fivebands.py](fivebands.py), [twohalf.md](twohalf.md) and the earlier checks. This concerns exactly the late raw formulas in [Stock.foldParts](../StockFold.lean) with the same uniform setup used throughout.

Keep the notation Q,A,p,T,Y,X,h,h₀,x,y,u,v of fourbands.md. Write M for the seven middle indices and Q_M for the rank sum of the native rows they touch. Costs below use the following convention. At fixed earlier native readings, a specified collection of d new big sign dimensions of native readings costs at least 32767d bits. Determining any s short multiplier slots on either sign costs at most 6144s bits by [marginal.md](marginal.md). Whenever the first number exceeds the second by at least 500, exclude that event. This counting precedes the affine integrations that use the ranks.

## Two refinements of the atom estimate

Start with an ordinary middle product maximizing the exterior rank sum of its touched packets, breaking ties deterministically. Use h=2 from its marginal. When trying to extend the list with i, hold all native readings touched by the used indices and i, and impose all previously used Y products. Append i if its multiplier is free on at least one sign on these directions. For a middle index free on both signs use a gain of two, otherwise one. Continue until no extension among middle indices works, then similarly for the endpoints. A failed extension remains failed when further observations are added.

Here the choices can use the true ranks before observing Y. For any fixed order and list of gains, each new rank test depends only on native readings touched through that step. Drop the requirement that this particular order was chosen, keeping just its successful tests, then use the reverse integrations of fourbands.md. This bounds an X atom on the branch by q^(−1024h). A union over orders, lengths and gains costs less than 2³¹, absorbed in the high-band rank price. This keeps the prior atom bound separate from h₀, which applies at fixed T.

Suppose j indices have been used with touched set J, and p₀=Q(J)−A(J) where A(J) uses E. Then single(p₀,j) in the checker bounds the whole rank gain of a failed extension. Likewise weak(p₀,j) bounds that of a middle single gain. These are a,b from fourbands.md with p₀ in place of the earlier Q(J). Indeed the existing native equations projected to P cost just p₀, and new whole and partial readings add at most their rank gains to this cost. Rank failure is on both signs in the first case and at least one sign in the second.

At either stop take the n omitted indices in its interval, the seven middle or all nine. For each omitted i write dᵢ,gᵢ for the increments of Q,A on adding its touched packets to J. The projected native cost is p₀+dᵢ−gᵢ. Let a be any lower bound on Σgᵢ. Let o=20 for the middle interval, 17 for all nine. The layout check verifies two bounds for packets outside J. To recompose the individual touched packets from one multiplier at a time, missing slots over the n indices total at most 11(n−1)+o. To recompose their union from all the multipliers together at most o slots are missing.

At fixed native readings on J an omitted multiplier lies in its native annihilator plus the j earlier equations. These spaces are known on both signs. Use the cheaper sign so the number of determining slots is at most (p₀+dᵢ−gᵢ)/2+j. Include the missing slots to recover the new native readings. With t=n(p₀+2j)−a, summing the individual bounds gives

    Σdᵢ ≤ D = ⌊(3072(t+2(11(n−1)+o))+499n)/(32767−3072)⌋.

Now count the multipliers jointly, using these same individual determining positions but filling only the jointly missing slots. The rank gain of their union over J is at most

    stuck(n,j,p₀,a,o) = ⌊(3072(t+D+2o)+499)/32767⌋.

Zero omitted indices cost zero. This argument uses the actual failed ranks, without a lower bound on any conditional atom after selection.

## Using the endpoints

First, for either endpoint consider the native rank gain of its whole packets over **all** other packets. If that gain exceeds private in stopped(), take five fixed high bands. Indeed hold T, E and the other eight Y readings. On the sign of smaller native rank on P there are at most ⌊Q/2⌋+8 equations. Price that multiplier through the complement of its whole packets as in [everyraw.md](everyraw.md). One free sign gives a uniform visible half, by fixing an affine complement. Its hash through the five high bands costs at most q^((640−1024)/2) in mean variation by the same collision argument. Thus in checking the other cases we can assume both gains are at most private.

Second, work on one big sign at a time. Give the native annihilator on P dimension i, and let z be the rank of the middle Y through T on that sign. By choosing a basis among those seven,

    Q_M ≤ middle(i,z) = 50z+4+⌊(6144(i+z)(7−z)+499)/32767⌋.

This is the whole-array count of fourbands.md on the middle interval only. Now fix its native readings. The annihilator W on P through T and the seven middle products is known on this sign, of dimension t=i+z. If both endpoint multipliers belong to a known space of dimension l on this sign then

    Q−Q_M ≤ edge_cost(l) = min(100, 4+⌊(12288l+499)/32767⌋).

Here 100 covers both touched sets, and at most two partial packets at the outer boundaries cost the four ranks. In particular use l=t if the endpoint increment on the sign is zero.

When four high bands are available, any one low band on which the pair still has positive rank on **both** signs after fixing that band and the middle works. Integrate the four high products on the good affine directions first, preserving T,P and hence this low product. Then apply twohalf.md to the chosen low image. Choose by T and take a union over the four alternatives for this last variation bound.

Otherwise each low band can be assigned to a sign where that endpoint increment vanishes after that band is frozen. If k bands are assigned to the same sign, both endpoint multipliers belong to the intersection of W+F_b over these bands, with F_b the 64-dimensional coordinate space supported on b. Its dimension is bounded by intersection(t,k) in the checker. For k=0 use 256, for k≥1 at most t+64, and for k≥2 also at most ⌊tk/(k−1)⌋. Indeed if the common image modulo W has dimension l′, choose representative lifts in each F_b. Subtract the first lift of each basis vector from its other k−1 lifts. These (k−1)l′ differences in W are independent by their disjoint coordinates away from the first band.

## Checking the alternatives

Use the high and low counts of fourbands.md. If the high count c is below five and the total is below five, then

    A ≥ a = 8(6−c) max(h,h₀),      p+x+y ≥ 8ch₀.

Thus loss=Q−a bounds p. Use the earlier whole-array tests required on x,y. Enumerate all splits of loss satisfying those lower bounds, increasing either true codimension if necessary. Each split gives an upper bound on Q_M from the two middle tests and on Q−Q_M from the available endpoint tests. For c=4 maximize the latter over assignments to the two signs. Taking the largest sum over splits suffices. Also record the largest separate bound on Q−Q_M as extra.

Use upper(first,h) of fourbands.md with the same first. This bounds every individual middle touched rank, since when one sign has middle rank zero the argument applies on each middle index. In stopped() take m used middle indices, e used endpoints, k=m+e and p₀ now at the middle stop. Evaluate cap, the upper bound on the selected middle rank sum, as before. Each current projected cost is bounded by both the current rank sum and p₀. Thus the earlier weak increment estimate can use their minimum. Placing the larger gains first is again valid by monotonicity. If h=2 and p₀=50 the first product has zero exterior rank. By the starting rule every ordinary middle has this property. Each of the six other middle indices then costs at most two exterior ranks, since any nonordinary one has at most one active partial packet. Each endpoint costs at most single(50,1)+4. This contradicts A≥a.

With total=cap+50e and final=min(loss,p₀+50e), bound Q as follows, taking the minimum.

* Use the bound of fourbands.md with the early and last single limits at costs p₀ and final. For two used endpoints also remove one endpoint's whole packets first, charging the other endpoint at 50, the partial packets of the removed endpoint at four, then its private limit.
* At the final stop use total plus stuck with n=9−k. A lower bound on the summed exterior increments is A minus the selected exterior rank by submodularity. For the true selected rank sum S and projected cost L this gives max(0,a+L−S). Substituting total and final for S,L in the full bound is valid since nL−max(0,a+L−S) is nondecreasing in both for n≥1.
* At the middle stop bound Q_M by cap plus stuck with n=7−m and zero exterior lower bound. Add extra, or 50e plus last+4 per omitted endpoint.

Require Q≥p₀+a, since p≥p₀. The only remaining possibilities in ordinary() have

    (h,x,y,u,v,c)=(3,2,2,1,1,3),    140≤Q≤149.

In these cases fix all E in addition to T and the middle products. On either sign, if the opposite native codimension on P was i, the new annihilator on P has dimension at most Q−i+1. Indeed the native rank on this sign is at most Q−i, and the middle rank cannot increase on a smaller kernel. Applying edge_cost with this dimension would contradict the middle bound on every split, as checked in the final loop. Thus both endpoint increments remain positive. They were exactly one on each sign, so the endpoint variation spaces are unchanged.

When either sign supplies a coordinate axis, use the free-half hash. Otherwise take the two-line dimension d of twohalf.md. If d≥690 use its joint five-band estimate on any fixed five high bands. All E can be retained, with the positive estimates averaged on the original setup marginal. When d<690, at fixed T the middle products alone give 2048 free words, followed by 2048−d dimensions from the endpoints. Use this actual atom bound in the affine tests. Loss through 25 on a band now suffices as checked by the script. Hence the total count is at least 10−⌊(Q+4)/26⌋≥5 using 26 as the divisor on both sides.

## No ordinary middle product

Use the sparse geometry of fourbands.md. With no ordinary endpoint, the zero-loss high choices there give at least five bands. With an ordinary endpoint and A<16 take h=1. For A≥16 use the following cases.

* Q≥60. Some endpoint has whole gain at least Q−50 as before. The seven middle indices together touch at most one active packet. Here row 23 is impossible since it allows only 23 active packets. Thus at most one middle product is active. Through E, T and the peers the sign cost is at most 48+2. This supplies the free-half hash.
* 54≤Q≤59. Start with the other endpoint and append the one with gain ≥Q−50. Both have whole active packets. Use at most ⌊p/2⌋+1 on the cheaper sign to get h=2. For A<32 this gives five high products. For A≥32 the same test even with one more equation gives h₀≥1. The two counts suffice since x+y≤2h₀.
* Q≤45. Some endpoint has at least ⌊A/2⌋−4 whole ranks. On the cheaper sign it escapes the native annihilator. Use h₀≥1 and h=1.
* 46≤Q≤53. For row 23 only Q=46 is possible. In that case A≤46, and a **single** raw endpoint at index 68 contains all active packets. Its whole gain is at least Q−4, with no more than 23+8 positions needed on either sign through E,T and the peers. Use the free-half hash. In the other rows the middle touches at most one active packet. On each sign the endpoint increment through E,T and the middle products is positive. Otherwise at fixed middle native readings, counting the two endpoint multipliers in a space of dimension ≤48+1 contradicts 32767(Q−6)>12288·49+499. If either increment is two or a coordinate axis occurs, use the free-half hash. Otherwise take d on these lines. Use twohalf.md at d≥690. For d<690 the original variation through T has at least 2048−689 visible dimensions, since it includes this endpoint variation. When h₀≥2 use the earlier two counts with divisor 16. For h₀=1 use divisor 10 on both sides by the checked loss through nine and x+y≤2.

## Prices

Every auxiliary exclusion involving multiplier counts is prior to observing the Y values used in its affine integration. Fewer than 2²⁸ applications of the 500-bit estimates suffice. One may count all used sets, omitted subsets, signs, bases and choices of low bands. Each individual omitted rank test only uses a used set and one new index. Each joint omitted test only uses the used set and the interval. Each basis count uses at most 512 choices. The two-line estimates and free-half comparisons cost at most 2¹³ applications of 2⁻³³⁵ in total, and in fact only four low choices and one high set per row are needed. The affine losses through 9 and 25 cost below 2⁻⁴⁰⁰ per test. Use the earlier 2000-bit prices elsewhere, allowing the list-order factor. With the common exclusion below 2⁻³²⁰ in marginal.md the sum is below 2⁻³¹⁹. Use the marginal trimming and first passage order of fourbands.md. The choice of comparisons is made on the earlier T data, and no calculation treats high affine changes as preserving high hashes on other bands.

For [smallbill.md](smallbill.md) use 960 planes with thirteen lists. The same 2⁻¹⁴³ bound holds with residual ceilings 52300, 47450, 42650, 37750 for zero through three covered products. Run [bill120.py](bill120.py). The test does not price the uncovered energies.
