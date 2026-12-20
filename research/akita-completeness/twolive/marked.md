# Three or more marked coloops

Use the assumptions of [minimum.md](minimum.md) for the two post signs of rank one, with at least three marked coloops after [positive.md](positive.md) and [shallow.md](shallow.md). The opposite sign may have only two moving interiors. The endpoint and budget arguments apply in both cases. The main count here covers at least three opposite movers. The [two-mover count](twoedge.md#three-or-more-marked-coloops) supplies the other branch. Together they imply **the greatest full interior projection m must exceed a** at any remaining miss.

Choose a sign of maximum earlier interior rank a. Its endpoint increment is zero. Write C, D and N as in [positive.md](positive.md) and let $X=C\cup D$, $x=|X|$. At least three members of C occur in the two endpoint expansions and both endpoints are live by [shallow.md](shallow.md). Every member of D is stationary on either sign after K. Thus all movers among the interiors on the opposite sign are in C. We will test that sign alone. In particular **p is the dimension of L on this opposite sign**, even when this is the smaller T0 rank.

Write d for the number of rows of D and b for the number of nontrivial classes in D. On the chosen sign X contributes
$$
                      r_0=x-d+b
$$
independent directions disjoint from the span of N. On the opposite sign N is inactive and each of the b classes also has rank one, so the opposite earlier interior rank g is at most $r_0$. Write v for the opposite endpoint increment, at most one.

## What to hold

In the absence of D, use the smaller observation of [cohort.md](cohort.md). Hold the products on N given z. Let V be the $8x+8$ positions for X and the endpoints. The chosen-sign products of X remain independent and the opposite sign is unaffected. The sibling test forces the full projection on X on both signs for $P_s\cap Z_V$, in the necessary affine translate from the fixed N terms. Here $x\ge4$ by [shallow.md](shallow.md). Moreover $g+v\le x$. Otherwise all X are independent on the opposite sign, with endpoint gain one. At most one can be marked in the endpoint relation there by [positive.md](positive.md). Every other member would have a lift with no companion on this sign, hence would be stationary after K. This contradicts even two movers.

When D is nonempty, use the original K throughout. **Do not hold N in the projection argument.** Take a genuine chosen-sign basis of size a, including C and one representative from each class in D. Its addresses have full projection from $P_s\cap Z_K$ on both signs. Here $5\le x\le7$, $2\le d\le x-3$ and $1\le b\le\lfloor d/2\rfloor$.

## The endpoint alternatives

Call the selected basis A in either case, so it is X for the V argument. The supported intersections on each sign have dimension at least $8|A|+4c$ where $c\in\{1,2\}$. Either use $c=2$ or one of the following holds at $c=1$.

* The two endpoints, or one endpoint and a member of C, have a local monomial relation on the tested opposite sign.
* Both endpoints are inactive on this sign and $g\le r_0-1$.

For $v=1$, hold the interiors. The endpoint projection argument of [deficient/three_short.md](../deficient/three_short.md) gives either eight endpoint-supported dimensions or at least four and the local monomial relation on the opposite sign. Add these dimensions in the kernel of the projection on A. The test concerns the actual received endpoint halves and uses the earlier marginal for the offset.

Suppose $v=0$. Work on the chosen sign. At least one expansion uses two or more members of A, since three members of C are marked. Any such expansion adds four dimensions by splitting A into two groups, each omitting a supported member. If both expansions do this and are independent, each can be tested with the other endpoint alone as a third group. This gives eight.

If the other expansion has at most one term, it must use a member of C. Otherwise three marked coloops supply three lifts of the first endpoint, each moving just that coloop, contrary to [deficient/disjoint_lifts.md](../deficient/disjoint_lifts.md). The first endpoint cannot occur in a missing equation on A and the endpoints. Use the two groups of A and the singleton endpoint as a third group. The remaining equation gives the endpoint and coloop alternative by [minimum.md](minimum.md). This coloop varies on both signs, also under the smaller observation when used.

Finally let the two expansions each use at least two terms and be proportional. In an equation no row of A active on both signs can occur. For such i take its sibling, the other basis rows, and the two endpoints together. Each group permits the required free half, since the common expansion is not an axis. Any remaining terms of A are in N, hence inactive on the opposite sign. An endpoint coefficient must occur. Hold the chosen sign fixed. If both endpoints are active on the opposite sign, use the single-sign pair comparison as in [cohort.md](cohort.md). Independent endpoints have their own pivot test. Parallel ones give a comparison or the local monomial relation on this sign by [deficient/two_groups.md](../deficient/two_groups.md) and [deficient/three_short.md](../deficient/three_short.md). The other terms of the equation are now fixed. If just one endpoint is active on the opposite sign, it cannot occur, by its own pivot. The remaining endpoint alone with the N terms has a free half on the chosen sign since a marked coloop varies with N fixed. This too gives a comparison.

When both endpoints are inactive on the opposite sign, $g=r_0$ would make each member of C a coloop there. It could move with no companion, contradicting even two post movers. This proves the last alternative.

A local pair on the tested sign gives cap 15 for either member, and joint T0 rank at most five on this sign by [projections/strips.md](../projections/strips.md). Its central rank is at most one with at most four additional end labels. In the smaller observation both members must lie in one class after V or both vanish there, since the difference belongs to L. These conditions use the earlier marginal on the local labels, with no indicator for the later choice of pair.

## Budgets on the tested sign

Write
$$
                        Q=p-7r_0-4c.
$$
Decrease Q by one for the alternative with both endpoints inactive. In the absence of D we have
$$
       \dim(P|_{V^c})\le p+g+v-8x-4c\le Q.
$$
With D present we have
$$
       \dim(P|_{K^c})\le p+g+v-8a-4c\le Q
$$
since $g+v\le a$ by [positive.md](positive.md) and the zero gain on the chosen sign. In all cases $\dim(P|_{K^c})\le Q$ and $\dim(L|_{K^c})\le Q-1$. On N use unconditional width p. Both inactive endpoints have the same width p. Each endpoint after the interiors has cap $p+x$. Indeed the cap is $p+g$ when $v=0$. In the full eight case with $v=1$ use $p+g+1$ by [projections/groups.md](../projections/groups.md), with $g+1\le x$ also when $d>0$. Otherwise use the strip cap.

## Projective classes when D is absent

Let r be the remaining rank on the tested sign after holding the V multipliers at the smaller observation. It lies in $[1,Q]$, with $\dim(L|_{V^c})\le Q-r$. The endpoints lie in the span of X, by the original reverse endpoint inclusion. At $x=7$ we have $V=K$ and $r=1$. After the V multipliers are held the omitted products contribute only a linear character. Hold the chosen sign fixed and use comparisons allowing this character throughout.

For the rest of this count assume at least three interior movers on the opposite sign. At $r=1$ choose any three interior movers after K. All nonzero rows are in their class after V. At $r\ge2$ partition the nonzero rows of X and the endpoints into k projective classes. At least three members of X remain moving after K. Every class either moves in its entirety or vanishes on passing from V to K. At $r=2$ at most one class vanishes since the kernel is one-dimensional.

The enumeration uses the following consequences of [interiors/starting.md](../interiors/starting.md).

1. With $k\le6$ there is no singleton. The other classes give at most five groups, each leaving the singleton free on this sign. Use the paired estimate for an interior and the ordinary estimate for an endpoint.
2. With $k\ge7$ use $r=2$. Indeed there are at most eight active rows. At $r\ge3$ a singleton exists and grouping into five groups is possible unless at least seven classes including the singleton lie in a plane of vector rank two. For seven classes this follows just by merging two independent images modulo the target. For eight, pair four of the other seven into two pairs independent modulo the target. Failure requires at least six of the seven in one projective class modulo the target. In this failure case the remaining outsider is a singleton free given the entire plane. These tests all use at most five groups.
3. At $k\le3$ no two-member class contains an endpoint. The other classes give two groups, with an empty group allowed. Apply the section on two-row classes containing an endpoint in [interiors/starting.md](../interiors/starting.md). When $r=k$ use the same restriction since such a class would be free given all others together. Differences of order at least two remove the added linear character. The one-endpoint estimate allows arbitrary modulation.

## Counting

Allow all nine physical rows. Use the exterior of the full 64-column band for any test originally on the exterior of K. This only restricts the equations to fewer positions. V always uses the actual X and both endpoints. No rank survival on an artificially enlarged K is assumed.

With D absent try every pair of movers after K in the enumerated classes, or all three pairs in the chosen triple at rank one. Start the T0 extension basis by all labels touching that pair, then the other interiors, then the endpoints. The pair has a homogeneous relation off K modulo L, with both coefficients nonzero. Apply [projective.md](projective.md) with budget Q. For two members of the same class after V apply it also off V with budget $Q-r+1$. Use the smaller rank bound, also at most five if this is the local pair.

Apply the following caps on all labels avoiding the first pair.

* Every inactive row after V has exterior cap $Q-r$ off V. This includes N. Unused padded interiors may be given the same cap.
* Each class represented by either held row has cap $Q-r+1$ off V since the representative is known. At $r=1$ use this cap on all X and endpoints even if some vanish.
* When the held rows span two distinct classes at $r=2$, use cap Q off V for any other active class. Otherwise use Q off K, decreased by one for any row stationary after K. Even one held moving representative makes this space known.
* Retain the earlier width caps. Decreases in Q by more than three are clipped to three, a relaxation.
* At $r=3$ if just two V-active rows vanish after K and form one class, also take a second test. Prioritize both pairs, the moving pair first. Bound their union rank by the sum of the first rank bound and the rank bound for the second pair off V with budget $Q-2$. Count only labels avoiding both pairs in the remaining rows.

When D is present take any three movers in C and test every pair from this triple. Use K throughout and budget Q for their starting rank. On remaining labels use Q off K for all, decreased by one for D and N. Use the unconditional cap 15 on D as well.

The count of labels avoiding specified rows uses the crossing-bit transfer of [positive.md](positive.md). At each such row a path with a crossing into it is forbidden, and none may leave it. Only an endpoint cap after interiors exempts the crossing it shares with one. A simultaneous local or inactive width cap still charges that crossing.

## Replay

~~~sh
bash check.sh
~~~

Use [classes.cpp](classes.cpp) and [cohort_geometry.hpp](cohort_geometry.hpp) for the first replay. The control [classes_control.cpp](classes_control.cpp) constructs the grid directly from absolute column indices, independently enumerates the classes and uses the reverse transfer. The lines with mover count three in [classes.log](classes.log) cover 517,378,512 trials over six blocks, four low bands, $p\le211$, all admissible X, c and the specified classes or triples. There are 44,546 primary survivors before the $c=1$ alternatives. After them only twelve remain, all with D present, block 28, band zero, $x=5,d=2,b=1,r_0=4,p=34$, both endpoints inactive, $Q=1$ after the decrease.

For these twelve, L has rank zero off K on the tested sign. D is stationary after K. Thus all its variable labels have slots only inside K by one-label activation. The path has internal zeros. By [projections/strips.md](../projections/strips.md) each member must have variable slots among the first two columns, since the last two columns are outside K. A live interior in block 28 requires such a label. Both rows would therefore need a start residue at least nine modulo eleven. The seven starts $((8\cdot28-124+i)256-16768)\bmod11$ are $2,5,8,0,3,6,9$ in order. Only one qualifies. This excludes every tail.

The homogeneous path equations are priced in [projective.md](projective.md). For additional single-row equations allow six blocks, four bands, 512 masks, 128 choices of X, two starting pairs with 36 possibilities each, four sign pairs, nine next rows and 1,024 space choices including the held representative, target and endpoint status. This is below $2^{47}$ equations at $2^{-137}$ each. No partition selected from later directions needs to be enumerated in these prices. Use the original $251/250$ selection factor. All paired, ordinary, local offset, strip and activation tests retain their existing comparison prices.
