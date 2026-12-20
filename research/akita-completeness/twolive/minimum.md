# Two surviving signs and a minimum full projection

Use the honest request, original tape, ranks and paid comparisons of [lateone/twosigns.md](../lateone/twosigns.md) and [projections/groups.md](../projections/groups.md). Keep the observed local T0 values z and the original target K. On each sign suppose exactly one product dimension remains after K. Each sign must move at least three interiors or exactly two with both endpoints by [interiors/quotients.md](../interiors/quotients.md). If both move the same two interiors, use [interiors/two.md](../interiors/two.md). Hence the union has size at least three. A high band is already covered by [lateone/circuits.md](../lateone/circuits.md). In a low band let a be the larger of the interior ranks modulo L before K, U the larger endpoint increment and m the greatest number of interiors with full joint projection from W on both signs. Here $W=P\cap Z_K$ on either sign, where P includes all products. The sibling argument applies before K, so m is at least a. The arguments in this note through [marked.md](marked.md) concern $m=a$. Except where specified, p is the larger local T0 rank. The underlying projection comparisons use the earlier law at z and do not require the post-target rank to vanish.

## A local consequence for any genuine basis

Choose a sign of interior rank a and a basis T on that sign. Consider one endpoint j, with its original four addresses. Suppose W fails to project fully on T plus j on some sign. A missing equation must involve j. The following properties hold outside the earlier comparison charges.

1. The endpoint lies modulo L on the chosen sign in zero or one basis direction. Indeed a free endpoint has its own one-pivot comparison. For an expansion using two or more basis members split T into two sets each omitting a supported member. Either set leaves j free on this sign, again giving the one-pivot comparison.
2. If j uses just i in T on the chosen sign, no other member of T can occur in the missing equation. Each is free given all others in that set on the chosen sign, so [deficient/two_short.md](../deficient/two_short.md) covers an equation involving it. The two remaining rows already give a comparison if j is free given i on the opposite sign, or if i is free given j on the opposite sign. In the second case the equation either has a coefficient on i, giving the sibling test, or only involves j, giving its free-half test on the chosen sign. Thus if either row varies on both signs, both do and they are parallel on both.
3. For such a pair the two-row comparison in [deficient/three_short.md](../deficient/three_short.md) gives an equation bound unless there is a local whole-ring monomial relation on both signs. No other row occurs in the equation. The tests integrate on the earlier law at z, without holding the products outside the equation. In this last alternative [projections/strips.md](../projections/strips.md) gives unconditional cap 15 on each row on either T0 rank sign.

This conclusion does not require that i be a coloop on the opposite sign. It applies to a single T plus j, even if more interior coordinates can be added to T elsewhere. In particular if j is active on both signs, it either adds four fully projected positions or satisfies the strip cap. If j is inactive on one sign it has the unconditional cap p, the larger rank of L, by [deficient/one_sign.md](../deficient/one_sign.md).

## No endpoint projection beyond a basis

Suppose m equals a and neither endpoint extends any chosen-sign basis fully on both signs. The endpoint increment on the chosen sign is zero. If a positive endpoint increment occurs on the other sign, a corresponding endpoint free given T on that sign already extends T, so U is zero.

Every chosen-sign circuit outside the coloops has the description of [projections/minimum.md](../projections/minimum.md). A member inactive on either sign has cap p. A member of a local pair has cap 15. A coloop active on both signs with a nonzero coefficient in an endpoint expansion has cap 15 by the preceding argument. A remaining coloop varies with no companions on the chosen sign. It is covered or has unconditional cap p+1 by [deficient/two_lifts.md](../deficient/two_lifts.md). The endpoint caps are at most max(p,15) as well.

For a at least two, the chosen-sign W projection has dimension at least 8a, and P has dimension at most p+a. Its exterior rank is positive since the post rank is one. Hence p is at least 7a+1, at least 15. Count a T0 basis on the sign of rank p using the unconditional bounds. The two outer cuts omit at most seventeen slots. Thus
$$
                11p \le 9(p+1)+17,
$$
which contradicts p at least 15. This excludes in particular mode zero of [projections/groups.md](../projections/groups.md) at m equal to a.

## Rank one on both earlier interior signs

Suppose m equals a equals one. Use both $U=0$ and $U=1$. In the latter case both endpoints are live and each endpoint increment is at most one by [deficient/disjoint_lifts.md](../deficient/disjoint_lifts.md). A basis interior on either sign moves after K, since the interior rank remains one. The circuit argument on both signs implies a common moving set D. Equivalently, an interior active on just one sign and an interior active on the other would give a full pair by the sibling test. All pairs in D are local whole-ring duplicates. The endpoint restriction gives a kernel of dimension at least $4U$ on each sign in W. Thus
$$
            p+1+U\ge 8+4U+1,\qquad p\ge8+3U .
$$

Every live interior outside D is fixed on both signs. On each sign the interior projection of W is the projection of the interior-only intersection, by the reverse endpoint inclusion. This is the projection of `L ∩ Z_K` since the sole interior rank survives. It is fixed before z. For a fixed interior j outside D, if its singleton projected fully, adjoining any member of D would give a full pair. Thus its singleton is deficient somewhere. For an ordinary row the smaller observation of [lateone/rankone.md](../lateone/rankone.md) and [shifts/argument.md](../shifts/argument.md) covers this known equation. The remaining rows outside D have just one variable slot and no nonzero fixed entry. This uses the same argument as the fixed rows of [lateone/twosigns.md](../lateone/twosigns.md), and concerns the original K.

On the T0 sign of rank p, consider all labels in D meeting columns 2 through 253, inclusive. They have rank at most one **jointly**. The proof of [projections/strips.md](../projections/strips.md) gives this on each pair. If any of these row spans is zero, the pair has an internal zero vertex and each of the other spans is zero. This also handles a fixed prefix in block 23. Otherwise the one-dimensional spans agree. A remaining label in a moving row occupies at most two slots at an edge. Since D consists of interiors this label crosses a boundary and its neighbor has at least nine slots. If that neighbor is in D, the label has already been counted in the common span. A live interior outside D cannot have such a label. A nonlive row cannot carry any nonzero label. Thus only crossings into the two endpoints can add rank.

Take every interior first. Independent labels outside the central span touching any other interior can only be endpoint crossings as well. An eleven-slot label cannot fit inside a one-slot row or split between two such interiors, and if its other fragment is in D then that fragment has at least ten slots and is already counted in the central span. There are at most two crossings between the interior rows and the two endpoints, counting all fragments in D and outside D together. The total T0 rank touching any interior is therefore at most three.

Each endpoint has conditional cap p+6 after all interiors by the endpoint bound of [projections/groups.md](../projections/groups.md) at a equal to one. Every label still to count has all eleven slots in the endpoints except for the two outer losses. Therefore
$$
                   11(p-3)\le 2(p+6)+17,
$$
which implies p at most six, contradicting $p\ge8$. This argument needs the minimum projection $m=1$ in both cases.

## Prices

All comparisons and exceptional tests above are among those of [lateone/twosigns.md](../lateone/twosigns.md), [projections/groups.md](../projections/groups.md), [projections/strips.md](../projections/strips.md) and the cited pre-target results. For an explicit additional one-sign allowance, a row, block, band, mask, two signs at each level, chosen basis T and priority ordering by D, other interiors and endpoints suffice. There are fewer than
$$
                 9\cdot6\cdot4\cdot512\cdot4\cdot128^2 < 2^{34}
$$
such specifications. Each costs at most $2^{-137}$ on the unselected law. The one-row projected-half tests use fewer choices and cost below $2^{-3645}$ each including the sparse union. Selection uses the original $251/250$ bound. The local pair tests retain their earlier prices on the original law. No extra choice of monomial or fresh setup is required here.
