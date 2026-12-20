# Three interiors active on both signs

Assume the two post signs and m equal to a as in [minimum.md](minimum.md). Choose a sign of larger interior rank a, called the first sign, on which neither endpoint gains rank. Suppose both endpoints are live. Suppose exactly three live interiors X are active on both signs before K and all three are coloops on the first sign. Require all three to move on the second sign after K. Suppose at least two of these three coloops occur in the endpoint expansions on the first sign. **These conditions are impossible at a miss.** Other live interiors may have any joint rank on the first sign.

Use the original setup before selection. Here p denotes the T0 rank on the **second sign alone**. No ordering of the two T0 ranks is assumed.

## Smaller observation

Write N for the live interiors outside X. They are all inactive on the second sign. Indeed a first-sign loop is fixed on both signs by [projections/minimum.md](../projections/minimum.md). The three movers on the second sign are exactly X. Let V retain the addresses of X and both endpoints, 32 positions. Hold the products of N at z. The X products stay independent on the first sign, and their second-sign law has not changed. Before any new multipliers are held, the pullback on V now lies in an affine translate with direction
$$
                             P_s\cap Z_V
$$
on each sign. The omitted terms are fixed digits multiplying the original setup entries. As in [deficient/three_short.md](../deficient/three_short.md), fixing these terms translates the necessary equations. Holding N does not change the space P obtained on subsequently holding all products.

The sibling test therefore forces a full projection on the 24 positions of X from the supported intersection, on both signs. These siblings have both signs free individually even given N. On the second sign let g be the earlier interior rank and v the endpoint increment. We have
$$
                1\le g\le3,\qquad 0\le v\le1,\qquad g+v\le3.
$$
Otherwise $g=3,v=1$. The three X rows are then independent on this sign, with all N inactive there. At most one of the three can be marked by the relation between the endpoints by [positive.md](positive.md). Each unmarked row has a lift moving no companion, so is stationary on this sign after K, a contradiction.

## Endpoint projection

We will use a number $c=1$ or $2$ for which both supported intersections have dimension at least $24+4c$. At $v=1$ hold the interiors. Use the endpoint comparison of [deficient/three_short.md](../deficient/three_short.md). Either there are eight endpoint dimensions, or the endpoints have a local monomial relation on the second sign and there are at least four. These dimensions are supported on the endpoint entries alone. In the latter case use the strip cap 15 on the **second** T0 sign for both endpoints.

Suppose $v=0$. Work with the endpoint expansions in X on the first sign after N are held. If one uses two or more rows, it extends X by four positions. If both use at least two and the expansions are independent, test either endpoint by splitting X into two groups, each omitting a supported term, with the other endpoint in a group by itself. This forces all eight positions. Otherwise the following alternatives suffice.

* Suppose both expansions have support at most one. Two different singletons are needed by the marking hypothesis. If neither endpoint extends X individually, the two partner pairs satisfy the local monomial condition on both signs by the single-endpoint argument of [minimum.md](minimum.md). In this argument each partner varies on both signs even after N are held. Thus both marked coloops have unconditional cap 15, and the third coloop is ordinary. All N have cap at most $p_*=\max_s\dim L_s$. Taking all interiors first and both endpoint caps 15 gives $11p_*\le 9(p_*+1)+17$, impossible since $p_*\ge7a+1\ge22$. The endpoint cap here is unconditional as well.
* A zero expansion on the first sign and a support of size at least two for the other still give four positions. In a missing equation on X and both endpoints the latter endpoint cannot occur, by the two groups of X and the zero endpoint alone. None of X can occur either as each is free given the other terms on the first sign. The zero endpoint must then be inactive on the second sign, or its own one-pivot test applies.
* If there is one singleton and one expansion with at least two terms, the larger expansion cannot occur in a missing equation, by the same three groups. The singleton must give a local monomial relation with its partner on both signs. Otherwise the smaller equation is covered by [minimum.md](minimum.md).
* If both supports have size at least two and their expansions are proportional, no X row i can occur in an equation on X and the endpoints. Use the sibling of i, the other two X rows together and both endpoints together. Holding the endpoints leaves i free on the first sign, since their common expansion is not an axis. Only an endpoint equation remains. When both endpoints are active on the second sign, they are either independent there, or the one-sign pair comparison on this sign gives the full projection or the local monomial condition there. For the pair comparison hold the first sign fixed. No other product occurs in this equation. The nonmonomial and offset tests are those of [deficient/two_groups.md](../deficient/two_groups.md) and [deficient/three_short.md](../deficient/three_short.md).
* Return to two different singletons when at least one endpoint extends X. If either endpoint j is free on the second sign given its own partner i, it cannot occur in an equation on both endpoints and X. Use i by itself and all remaining terms except j in another group. The latter leaves j free on the first sign. If both endpoints vary on the second sign and both are parallel there to their respective partners, the two pairs need not be independent there. However in the only case below requiring a local pair, the rank after V is two and the endpoints are parallel there to the **same** singleton in X. Since all X and both endpoints then move after V, at most one of the two distinct partners is in this singleton class. Thus at least one endpoint is free on the second sign given its own partner already before V. The other must satisfy the single-endpoint local condition or also give the full projection.

All local pair conclusions here refer to the observation of just the labels touching those two products, as in [deficient/monomial_graph.md](../deficient/monomial_graph.md). In particular a chosen-sign expansion after N are held is used only for a comparison on the indicated law. For a monomial offset the indicator is removed before taking the earlier marginal given the local T0 labels. No rank assertion is conditioned on the monomial event.

These arguments give $c\ge1$. Use $c=2$ whenever the full projection or the eight endpoint dimensions have been established. For the rank-two case defined next, if $c=1$, there must be a local monomial pair among the two endpoints and their common singleton, on the second sign. A local pair is active in the same class after V since its row difference belongs to L. For either c, after the interiors both endpoints have cap p+3. This follows from the zero increment when $v=0$, from $g+1\le3$ and the known seven-dimensional endpoint intersection before their addition in the full case when $v=1$, or from the two strip caps when $v=1$ with a duplicate. The inequality $p+3\ge15$ follows from the displayed lower bound on p below.

## Remaining classes on the second sign

Now hold the V multipliers on the law given z and N. The N terms supply at most an additional linear character. Hold the first sign fixed. For the rank r remaining on the second sign we have
$$
    1\le r\le Q,\qquad
    \dim(P_2|_{V^c})\le Q=p-21-4c,\qquad
    \dim(L_2|_{V^c})\le Q-r .
$$
The rank follows from the earlier supported projection and the increment at most three. The endpoint inclusion still puts both endpoints in the span of X modulo $L_2+Z_V$.

If $r\ge2$, no projective class can be a singleton. Give each other class a separate group in the single-sign comparisons of [interiors/starting.md](../interiors/starting.md). At most four groups are needed, with an empty fifth if desired. The paired and ordinary estimates take an arbitrary linear character. Since there are only five products, exactly two independent classes remain. A class consisting of one interior and one endpoint has a comparison after holding the other class. Use the nonmonomial split on that sign or [modulation/one.md](../modulation/one.md), both with the added character. A pure endpoint class is impossible since X spans these two independent classes. Hence $r=2$, one class consists of a pair of interiors, and the other of the remaining interior with both endpoints. All five move after the original K since each class contains an X mover. This justifies the endpoint cases requiring the common singleton above.

## Packing the labels on the second sign

Permit all nine physical rows for the label count, including their cuts, with unused interiors treated as extra N. For the larger target K use the full 64 columns of the band instead of the actual subset. This only relaxes the tests. The true relations still hold on its smaller exterior, and counting labels in a nonlive row can only enlarge the maximum. No rank is required to survive after these extra columns are deleted. The V set always uses only X and the endpoints.

Take any pair of X rows at $r=1$, or any pair among the five rows at $r=2$. Prioritize their labels in a T0 basis on the second sign, followed by other interiors and then the remaining endpoints. Use [projective.md](projective.md) to bound the initial pair rank.

* At $r=1$ use the exterior of V with budget Q, since the fixed space there is the restriction of L of dimension at most $Q-1$.
* At $r=2$ use the exterior of the full band with budget Q, since one dimension remains outside the original K. Within a class also use the V exterior with budget $Q-1$. Take the smaller bound.
* For a local pair on this sign, use also rank at most five. The joint central rank is at most one by [minimum.md](minimum.md) and each row has at most one further label wholly in each terminal two-column strip. Its two rows have unconditional width cap 15 even when a different initial pair is used.

Count the remaining labels **avoiding** the initial pair. On N use unconditional cap p and exterior cap $Q-r$ off V. For every other row whose class has a held representative the candidate space off V is known from L and that representative. Its cap is $Q-r+1$. Any uncovered class at $r=2$ still has cap Q on the exterior of the full band by using a held row moving after K. The rank-one test permits all remaining rows this known V cap even if an endpoint is stationary. The endpoint cap p+3 applies to the slots first touched at the endpoint stage. These are precisely the tests of [positive.md](positive.md) in the specified priority order.

## Replay and cost

```sh
c++ -std=c++17 -O3 cohort.cpp -o cohort
./cohort > cohort.new
cmp cohort.new cohort.log
./cohort plain > cohort_plain.new
cmp cohort_plain.new cohort_plain.log
python3 -B verify_cohort.py
```

The replay tries all 35 choices of X, six blocks, four low bands, each c and all $p\le211$ satisfying the rank bounds. At rank two it tries all three class partitions. At $c=1$ a preliminary relaxation drops the duplicate condition, then tries each of the three eligible pairs. Among the 1,231,440 trials there are 21 surviving class assignments without the extra path weight. No assignment survives with the weight. The independent reverse transfer builds the grids by column, verifies the plane arithmetic, and checks that the ordered cumulative costs never decrease on adding the weight. It thus suffices to apply that improvement to the plain survivors. The full run is included in [check.sh](check.sh).

Use the exceptional prices of [projective.md](projective.md) for all path equations. For the conditional row equations allow six blocks, four bands, 512 masks, 35 choices of X, 36 starting pairs, nine next rows, four sign pairs and 128 candidate spaces, including the choice of representative and target. This gives fewer than $2^{42}$ equations at $2^{-137}$ each. The other prices are the existing fixed-character, local offset, activation, strip, modulation and paired estimates, with original selection factor $251/250$. No search over directions after reading the output is used.
