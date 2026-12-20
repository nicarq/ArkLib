# Two moving interiors on one sign and a different moving set on the other

Use the fixed request and the original unselected honest proposal of [the two-sign calculation](../lateone/twosigns.md). Suppose both post-target ranks are one and the target band is low. On sign x exactly two interiors move after K, in a set X. On y let at least one interior outside X move. This includes two different two-element sets. Both endpoints move on x by [the line comparison](../interiors/quotients.md).

Use the original observed local T0 values z and target addresses K. Let $f,g$ be the interior ranks modulo L on x and y before K, $a=\max(f,g)$, and $p=\max_s\dim L_s$. Write P for the span of L and all the product rows at z on each sign, and $W=P\cap Z_K$. Let m be the largest size of an interior set on whose addresses both W spaces project fully. **At a miss outside the earlier comparisons and the exceptions below, $m>a\ge2$ is impossible.** No tape or proof parameter changes.

The case $\min(f,g)=1$ uses the part for $m\ge3$ of [the smaller-sign count](../lateone/smaller.md). That part uses just one sign with both its interior rank and post-target rank one, an anchor on it, and the m-interior projection and endpoint bounds on both signs. The other sign's post-target rank is used only in that note's separate $m=2$ argument. Hence take $f,g\ge2$ here.

## Two exterior bounds on the same basis

Choose **any** interior i moving on y and stationary on x. Use all such choices separately. Write $U\le1$ for the larger endpoint gain. Use [the endpoint increment test](../deficient/three_short.md) and these cases.

| Mode | U | c | Condition |
|---|---:|---:|---|
| 0 | 0 | 0 | $\min_s\dim W_s<8m+4$ |
| 1 | 0 | 1 | $8m+4\le\min_s\dim W_s<8m+8$ |
| 4 | 0 | 2 | $\min_s\dim W_s\ge8m+8$ |
| 2 | 1 | 1 | Local endpoint relation on a sign gaining one |
| 3 | 1 | 2 | All eight endpoint-supported dimensions on both signs |

In the last two cases at least $4c$ endpoint-supported dimensions are in the kernel of projection on the m interiors. Put
$$
 Q_x=p+f+U-8m-4c,\qquad Q_y=p+g+U-8m-4c.
$$
These bound the exterior ranks of P on the two signs, each at least one. The exterior ranks of L are one smaller than those of P. In the physical counts allow the entire 64-column band in place of K. The actual projection tests always use K.

A label is a T0 image index. A rank count selects a basis on either T0 sign, in a deterministic priority order with ties broken by label index. Use the sign of rank p for a full count. Start with labels touching i. All positions occupied by selected labels in any interior outside X have exterior cap $Q_x-1$ on that row. Indeed the product row there belongs to $L_x+Z_K$, known before reading z. On y, after holding the labels of i, every exterior row belongs to the restriction of $L_y+\operatorname{span}(B_i)$. Thus the selected labels **avoiding i** have exterior cap $Q_y$ in each row. This omits the other fragment of a crossing into i. Both bounds apply by [one-sign projection](../deficient/one_sign.md). A row cap counts slots, so a crossing can contribute on both sides.

### Conditional support

Use the short-exterior refinement of [the projection count](../projections/successor.md#the-exterior-in-all-four-bands) separately for each bound less than eleven. For x use the stationary interior rows. For y first hold the labels at i. A label is eligible if its input vector is outside the span already held on at least one T0 sign. At the x observation nothing has been held. At either observation, every other slot is fixed, including all data preceding the T0 region. The known exterior space must project onto every eligible fragment by the single-label test. Its space of differences for one row can be restricted to the union of that row's eligible slots. This restriction is known at the same observation.

With exterior bound q less than eleven, eligible fragments outside the band lie in at most four segments, starting from either physical end of the row or either side of the omitted band. For each segment type k choose its maximum length $M_k$ across the tested rows, allowing zero. Start with the physical lengths no greater than their maxima. For upper lengths $w_{rk}$ still allowed in row r, its exterior budget is at most
$$
                         q-\max_k(M_k-w_{rk}).
$$
Indeed the deleted part of a longest segment has that much projection rank in the common exterior space. Remove fragments longer than this budget. Between two tested rows, if one exterior fragment is impossible, the crossing cannot supply its other exterior fragment. Iterate and reject any unattainable maximum. One may discard a resulting table if another admits every cut and at least as many complete labels at every exterior charge. When both bounds apply, use the smaller count of complete labels and require each selected cut to pass both. The two maximizing choices of complete labels may differ, which gives an upper bound.

This argument controls only eligible labels at the respective observation. There is no unconditional exterior estimate on a row moving on both signs. No union over active labels or numerical support lengths enters the comparison price.

## Projection and row tests

By [the sibling test](../deficient/two_short.md), each interior basis on either sign projects fully on both. Enlarge a projected set by inclusion to a maximal one T. It spans both signs, since a further independent row on either sign would project with it. Take T containing i and put $t=|T|$, so $a\le t\le m$. It contains an x basis meeting X and a y basis through i. Call an interior double if it is nonzero modulo L on both signs. Call it ordinary if it is zero on one sign or can vary by itself on a sign with all other products held fixed. Its unconditional cap is p in the former case and $p+1$ in the latter by [the lift argument](../deficient/two_lifts.md). An ordinary interior outside T must be zero on a sign.

For a missing equation on T and an omitted interior j, take its exact support S, necessarily containing j. No member is free given the other members on either sign. When $t\le a+1$, every double in S needs a common parallel in S, meaning another double proportional to it on both signs. To see this, extend it to a basis on the rank-a sign, give the rest of that basis one group and each of the at most two omitted rows a separate group. In the absence of a common parallel these groups and its sibling give the [one-pivot test](../deficient/interior_projection.md). The same test applies to a double interior when replacing j by an endpoint of zero increment. If T is a basis on either sign, the unique circuit test on that sign gives a stronger conclusion. A double member of the circuit forces a local whole-ring monomial pair, with unconditional cap 15 on each row by [the strip bound](../projections/strips.md). This unique circuit argument also applies to a basis plus one row without maximality, whenever their joint projection fails.

### Local counts

Use [the simultaneous test after T](../projections/groups.md#a-simultaneous-cap-after-a-projected-set). Write $r_T$ for an upper bound on either T0 rank touching T. After a set R has been read, let $b_j(R)$ be the sum of $11-w$ for boundary fragments of width w in j not already touching R. For R containing i one may omit fragments individually exceeding both exterior bounds. Define
$$
 C(x,j,R)=x+\left\lfloor (x+b_j(R))/10\right\rfloor .
$$
A known space of dimension at most $x+d$, for d the larger additional T0 rank, forces $11d-b_j(R)\le x+d$. This gives the slot cap C on the newly touched labels. The candidate projection is computed from T since the endpoints add only endpoint-supported directions modulo the interiors. The projected-half comparison with just the labels on $T\cup\{j\}$ and the products of T held gives on some sign
$$
 B_j\in L_{T\cup\{j\}}+\operatorname{span}(B_T).
$$
Here $L_R$ uses only the labels meeting R. As in the original test, use the conditional uniform law after dropping the event selecting T. The initial cap uses $x=r_T+t$. For $t\le a+1$ an outside double is a common parallel to a row in T, giving $p+1$ after T. Every other outside row has unconditional cap p. For $t=a$ the local pair alternative gives whole-row cap $\max(p,15)$ for all outsiders.

If $f=g=a$ and $t\le a+1$, use $x=r_T+t-a+1$. Indeed an outside row nonzero on only one sign is also parallel to a row of T on that sign, as proved below. Thus on whichever sign supplies the local inclusion, intersect with L or L plus one row of T. The displayed space maps onto rank a modulo L, so this saves at least $a-1$ dimensions.

In mode zero with $t=m\le a+2$ use [the endpoint test](../projections/edge.md). Each retained half beyond T has an equation, so the local inclusion holds on **both** signs. Each endpoint is zero or parallel to one row of T on the rank-a sign. Use $x=r_T+t-a+1$ for the endpoints. When $t\le a+1$, take $x=r_T+t-\min(a-1,f,g)$ for outside interiors, intersecting on the rank-a sign for a double and the inactive sign otherwise. Test these rows and endpoints together immediately after T.

In mode one with $t=m=a+1$, use the [two endpoint orders](../projections/successor.md#intersections-for-the-local-caps). An equation beyond T uses at least one endpoint. With only j in its endpoint support, give it both $p+1$ and $C(r_T+t-a+1,j,T)$, with the other endpoint at $p+a$. With both in the support test each order. After the first endpoint k at $p+a$, use $R=T\cup\{k\}$ and give j both $p+1$ and $C(r_R+t-a+2,j,R)$. The endpoint in question is zero or parallel to a row of the earlier set on the rank-a sign by splitting a basis and giving the extra interior and other endpoint their own groups. This reasoning needs only the displayed upper bound on the smaller W dimension.

For a live j whose singleton projection fails, apply [the singleton calculation](../projections/singleton.md) with a basis A of the failing sign. It gives unconditional cap
$$
                         r_A+\lfloor(r_A+20)/10\rfloor .
$$
Indeed the local inclusion now places j in $L_{A\cup\{j\}}$ on some sign, fixed before z. Use the larger bound over candidate bases and allow the label rank of $A\cup\{i\}$ for $r_A$. A nonlive j has no active slots and also satisfies this cap.

### Orders and finite ranges

After a basis A of rank r read with i, all further interiors have cap $p+r$ on slots newly touched after that initial group. After the same group endpoints have cap $p+r+D$, where D is five in mode 2 and U otherwise, by [the endpoint bounds](../projections/groups.md). Test the other interiors and endpoints together and also with endpoints last. After all interiors use $J=p+\min(f,g)+D$, decreased to $p+1$ in mode zero for $m\le a+2$ by the split of a maximum projection. A local relation between endpoints on one sign gives joint T0 rank at most five on either rank sign by [the width-two path](../lateone/smaller.md#pair-bounds). Require the interior prefix rank plus five to reach p, and put endpoint 0 last at cap 15. The conditional local space there has dimension at most six once the partner is read.

For the local counts read $A\cup\{i\}$, then the rest of T, then the omitted interiors and endpoints in the indicated groups. The anchor is always read first within the initial group. A selected crossing pays each unconditional cap and pays a conditional cap exactly where the label is first touched, including both sides in a tie. A prefix count includes only labels touching that prefix. Each count can use a separate deterministic extension basis. For each cut choice fit as many whole eleven-slot labels as possible in order of increasing exterior cost. The transfer needs one bit for the incoming crossing.

The windows begin at $256(8b-124)$ for $23\le b\le28$. Label l starts at $16768+11l$. Use all four low bands and permit all nine rows in the count, padding missing interiors with zero rows. Test $3\le m\le7$, $2\le a<m$ and $8m-a+1\le p\le211$, with both Q bounds positive. For an initial filter replace f and g by a in Q and J, writing the resulting bounds as Q and $J_*$. Then
$$
 11p\le a(64+Q)+(7-a)(p+a)+2J_*+17+20a+40.
$$
Pad a y basis through i to a interiors. The first group has its band and exterior allowances, with at most twenty additional slots for the two fragments sharing labels with i. At most $20a$ slots are lost at the edges of that group, twenty further slots at the endpoints, and seventeen at the outer cuts. These are deliberately loose bounds.

## Equal ranks

Let $f=g=a$. For $t=a$, T is a basis on both signs. If i is not a global x coloop, some omitted row uses i in its x expansion. The single circuit involves the double i, forcing a local pair with i. Test this case with cap 15 on i and its partner. If i is a global coloop, every maximum projected set contains i because it spans x. Thus in looking for at least one maximal set through i, either the stated local test must pass at $t=a$ or there is a larger such set. This reduction only discards an alternative for finding a witness. A smaller maximal set might coexist with a larger one.

### The single dependencies

At $t=a+1$ let $D_x,D_y$ be the exact supports of the unique dependencies of T on the two signs. Deleting any member of either support gives a basis on that sign. Test every such deletion. A singleton support is the sole zero row of T on that sign. Exclude a zero x mover or zero y anchor. Also $|D_x\cap X|\ne1$ by taking the relation into the post-target quotient. If both supports coincide in a two-element set P, it is the unique common pair in T. At $t=a$ the supports are empty.

For a missing equation involving an omitted j write $Z=S\setminus\{j\}$. A member of Z can lie in the span of the other members of Z on sign s only when $D_s\subseteq Z$ and it belongs to $D_s$. This gives the following restrictions.

* If j is nonzero only on x, every member of Z must be dependent in Z on y. Thus Z equals $D_y$. If Z contains a double, this double needs a common partner in Z, so $D_x=D_y=Z$ is a pair. Otherwise at most one member of Z can be nonzero on x, since a nonzero x member would have to be the y loop. In either case j is parallel on x to a member of T. The same argument applies with x and y exchanged.
* For a double j choose its common partner h in Z. Every double of Z other than h either has a common partner in Z or is also parallel to h on both signs. Thus all such doubles are in the unique common pair P if present. If h is free on both signs given $Z\setminus\{h\}$, hold those other products and use [the whole pair comparison](../deficient/three_short.md#pair-tests-used-below). This forces the local strip cap on h and j. Test all such pairs with matching x movement. None passes.
* Otherwise one dependency $D_s$ lies in Z and contains h. If there is a common pair in T then h belongs to it. Indeed the unique dependency on either sign is that pair. If there is none, h is the only double of Z. The dependency containing h must use at least one other row nonzero on s. It is a singleton loop on the opposite sign, the only such row. Thus the supports are $\{l\}$ and $\{l,h\}$ in some order.

Let B be P in the common pair case, $\{h\}$ in the singleton and pair case, and empty otherwise. Let F be the union of the singleton supports. A double outside T can only use a member of B as a common partner. A single-sign outsider can only use a member of B or F on its active sign. In particular if there is an x mover outside T there must be one in $B\cup F$. With B empty all outside rows have unconditional cap p. When B and F are both empty, every outside row is fixed. Its singleton must be deficient if live, since an equation on T and j cannot involve a double of T without a common partner. Apply the singleton cap.

Each double in $T\setminus(D_s\cup B)$ is now a coloop on s among all interiors. Indeed the other rows of T span a space containing each outside row on that sign by the preceding alternatives. Enumerate the doubles in T lacking the ordinary cap and call this set H. Test the other doubles at width $p+1$. The next restrictions count only the certified coloops in H.

### Marked coloops

Every such coloop must occur in the endpoint expansions, or in the relation between the endpoints when the increment on its sign is one. Otherwise it has a lift fixing all other products. The [disjoint lift and coloop argument](../deficient/thin.md#endpoint-restrictions) bounds their number by four on either sign with zero endpoint gain and by one on a sign gaining one. In mode zero the upper bound is two on both signs, since each endpoint is parallel to a row of T or zero on each sign.

In mode zero a certified coloop in H on **both** signs requires a local pair with an endpoint. An endpoint using that coloop on x is parallel to it. If independent on y, or zero there, the two groups or sibling split in [the common coloop test](../projections/groups.md) would extend T by four positions. Otherwise hold the other members of T and use the pair test on the two free signs. The local alternative gives cap 15 on both rows. Also, if T consists of doubles and has no common pair, every missing equation on T and one endpoint must use a member of T since the endpoint moves on x. Each such member needs a common partner, which can only be the endpoint. At most one member can occur. Thus test each endpoint for a local pair with an x mover from T.

In mode one take three certified common coloops in H if available. Apply the [three-mark argument](../projections/successor.md#mode-one) to these three. On either sign each must be used. Three uses by one endpoint give three disjoint lifts. If both endpoints each use at least two of the three, and their expansions are independent, test each endpoint with T split into two groups each omitting one of its marked coloops and the other endpoint as a third group. This gives the excluded eight positions beyond T. If proportional, use the two-group endpoint comparison with the same split. In its local alternative require the endpoint pair rank at most five and the later endpoint cap 15 as above.

Consequently, if this local alternative fails, the uses split two and one on both signs. On x the endpoint using two is covered by the split and the other endpoint alone. For the endpoint using one mark h, use $T\setminus\{h\}$, h and the other endpoint as groups. Unless this endpoint is parallel to h on both signs, each group leaves it free on at least one sign. In the parallel case the other endpoint uses the other two marks and omits h on each sign. Thus both $T\setminus\{h\}$ and the other endpoint allow h to vary on both signs. The [two-group pair test](../deficient/three_short.md#pair-tests-used-below) forces a local whole pair with h or gives all eight positions. The count tests both possible endpoint orders and every relevant marked coloop.

## Unequal ranks at one extra projection

Use an ordinary mask O over all seven interiors, padding nonlive rows as ordinary. Write $J'=I\setminus O$ for the double rows without the ordinary cap. Try both possibilities for whether i is zero on x. List every possible y basis through i and x basis through i if active there. When i is zero on x use all x bases instead. For each listed basis A require a maximal extension T containing A and i. In the last case $A\cup\{i\}$ projects fully because every member of A is free on x with the others and i held, and an equation on i alone is covered on y.

For each proposed T require both signs' bases and all the slot tests. At $t=a$ every member of $J'$ outside T needs a local pair by the one-circuit test. Give those members simultaneous cap 15. Then iterate the following deletions.

1. Delete every extension lacking a retained basis on either sign.
2. For an x basis meeting just one of the two movers, require the basis with the other mover substituted. The coefficient on the first mover in the expansion of the second is nonzero by the post-target quotient. The substitution preserves the membership of i.
3. For a listed basis A through i, any member of $J'$ absent from every remaining extension of A must admit the strip cap. Otherwise the single circuit test makes $A\cup\{j\}$ fully projected, giving an extension through i containing j. For this individual strip check use the exterior tests, cap p on i if inactive on x, cap 15 on the indicated row and the endpoint bounds after all interiors.

Every genuine basis and genuine maximal extension through i survives these deletions by induction. In particular every genuine T through i contains a basis through i on either sign where i is active.

## Replay and last records

Run `bash check_fourmoves.sh` from this directory. [The replay](fourmoves.cpp) uses [the geometry and costs](fourmoves.hpp) and prints [the full counts](fourmoves.log). The first column of counts is the number of tuples passing the initial y basis test before X and the two support refinements. The next columns count choices after X, the two supports and the two basis tests, with a strip partner required for the smaller equal-rank witness as above.

* At $m\ge a+2$ there is no witness. At $m=a+1$ there is no equal-rank witness of size a with a local partner for i.
* With equal ranks and $t=m=a+1$ there are 491, 11,174, 17,655 and 144 initial choices at $a=2,3,4,5$ respectively, and none at six. The dependency and coloop pass leaves thirteen records. All have block 26, band 0 or 3, mode one, $a=3$, $p=44$, and a **unique T per profile and anchor**. Every retained pair of dependencies coincides on two members. Thus every member of T is double. Even the internal common pair fails the two strip caps together. Each individual outside interior fails the singleton cap.
* For unequal ranks the initial tests leave 3,255 distinct profiles including X and i. The ordinary and basis pass leaves only block 28, band 0, mode zero, $f=4,g=3,m=5,i=7$. Both possibilities have i active on x and the only y basis through i is $\{1,4,7\}$. The checks of these assertions run over every surviving ordinary mask and both support tables.

For an equal-rank record take any j outside T. It is live and its singleton projects fully by the failed cap. The pair $\{i,j\}$ must project fully. Otherwise an equation on both would need common parallels since i is double, and the local pair cap between i and j has already failed. Extend this pair by inclusion. A size-m extension contradicts uniqueness. In a size-a extension some member of T has been omitted. This double requires a local pair with a member of the extension by the unique circuit argument. A partner outside T has failed the outside pair test, and a partner inside T has failed the only possible internal pair test. This excludes the smaller extension as well.

At $p=42$ the x movers are 4 and 6. At least one of 2, 3 and 5 lies outside O. This row is active on y. It must be parallel to 7 there since no y basis through 7 contains it. It therefore moves on y and is stationary on x, so choosing it as anchor must pass the entire count. Only anchor 7 passed.

At $p=44$ the x movers are 1 and 6. Every retained ordinary mask is $\{2,3,5\}$ and the only maximal extension through 7 is $T=\{1,4,6,7\}$. This is an x basis containing the double 7. An outside row using 7 in its x expansion would force a local pair involving 7 by the unique circuit test. Such a row would be double and could not be ordinary since T spans both signs. Hence 7 is a global x coloop. Every maximum must contain 7, contradicting the size of T.

[The control](fourmoves_control.cpp) reconstructs labels directly at each physical slot. It independently checks that the retained support tables dominate every feasible maximum-length choice for both kinds of observation. It compares the transfer with exhaustive cut selection on a deterministic sample of row budgets and prefixes. It also checks the small dependency implications by enumerating abstract supports and detecting exactly which members of Z are dependent within Z. [The control log](fourmoves_control.log) gives 7,392 support families, 136,089 feasible maxima, 25,200 direct transfer comparisons and 3,396 dependency cases. The algebraic comparisons and probability bounds are used as cited, outside these finite checks.

## Additional price

All known-space tests use the original honest law at the stated earlier observation. The support tables depend on the fixed label vectors and geometry, and the numerical count relaxes the same deterministic tests. For the additional one-sign tests allow six blocks, four bands, 512 live masks, four pairs of signs, seven anchors, nine tested rows, $5^9$ assignments to the remaining priority groups after the anchor, 128 choices each for A and T and 1,024 further space or partner choices. This is fewer than $2^{67}$ applications at $2^{-137}$ each. The local projected-half tests use fewer choices at less than $2^{-3645}$ each including the sparse union. Together the new charges are below $2^{-69}$ after the $251/250$ selection transfer. The earlier sibling, line, lift, endpoint, pair, monomial and strip tests retain their stated prices. This argument uses no additional choice of a monomial or field-valued slope.
