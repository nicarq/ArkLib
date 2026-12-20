# A positive endpoint increment on the larger interior sign

Use [minimum.md](minimum.md) with m equal to a and choose an interior sign of rank a on which the two endpoints add a dimension. **This is impossible at a miss.** The chosen sign may be either one in a tie. This does not yet treat a gain confined to a strictly smaller sign.

## A common cap with an anchor

By [minimum.md](minimum.md) take a at least two. Both endpoints are live and e is two. Write I for the live interiors, h for their number and k for the number of active big entries, $k=8h+8$. On either sign set $Q_s=\dim(P_s|_{K^c})$. There is one dimension beyond the exterior restriction of L on each sign. The full projection onto a basis, and four further endpoint dimensions in the kernel of that projection, give
$$
 1\le Q_s\le Q=p-7a-3,\qquad H=k+Q.
$$
The bound is common to both signs since both endpoint increments are at most one.

Any row stationary after K on either sign lies there in $L_s+Z_K$, known before the T0 values. Its exterior cap is $Q-1$. Choose any interior i moving after K on either sign, using that sign for its conditional space. Once all labels touching i are held, every row lies there in $L_s+\operatorname{span}(B_i)+Z_K$. This known space has width at most H and exterior dimension at most Q on the event. Use these two bounds on all selected labels **avoiding i**. Count on a T0 sign of rank p, taking an extension basis with the anchor labels first, then the remaining interiors, then both endpoints. Only the anchor's own labels are exempt from the two conditional caps. At the last stage each endpoint has the conditional cap p+a+5 from [projections/groups.md](../projections/groups.md) on slots first touched then.

The separate bounds apply to the same deterministic basis. The one-sign projection of [deficient/one_sign.md](../deficient/one_sign.md) uses each space at the earlier observation specifying it. A space defined by the observed rows may have a wrong dimension outside the profile. Test a deficient projection when available and apply the probability estimate without conditioning on the profile.

## Interior types

Take the circuit classification of [projections/minimum.md](../projections/minimum.md) on the chosen sign. Write D for the union of nontrivial duplicate classes active on both signs. Write C for the other interiors active before K on both signs. They are coloops of the chosen interior matroid, meaning each can vary there while the other interiors are held fixed. Write N for the remaining interiors.

A loop on the chosen sign is fixed on both signs, so all of N are inactive on the opposite sign. Every opposite mover belongs to C or D. Thus $|C|+|D|\ge2$. Each duplicate class is one independent direction, disjoint from the coloops and from the span of N. A circuit touching a member of D must be a pair in that class. Consequently for b classes the rank of N is exactly $\ell=a-|C|-b$.

With a positive endpoint increment there is at most one marked coloop in C. Indeed, express one endpoint through the other and an interior basis. If two coloops have nonzero coefficients, the first endpoint has three disjoint lifts, one moving the second endpoint and the other two compensating with one coloop apiece. Use [deficient/disjoint_lifts.md](../deficient/disjoint_lifts.md). Let E consist of the marked coloop, or be empty. An unmarked coloop has a lift fixing every other product including both endpoints. For a member of C the argument in [deficient/two_lifts.md](../deficient/two_lifts.md) gives either a comparison or $B_i\in L_s+Z_{K_i}$ in a known space of dimension at most p+1. In particular it is stationary on the chosen sign.

The unconditional width caps are p on N, p+1 on C outside E and 15 on D. Rows in N and C outside E have unconditional exterior cap $Q-1$. The only possible chosen-sign movers are E, D and, if $\ell>0$, N. Each true mover must pass as anchor. These are statements on the original K. They do not delete the coordinates of rows merely inactive on one sign.

## Central labels of a duplicate class

An independent label set contains at most b labels touching columns 2 through 253 of members of D. Indeed the central joint rank is at most one within any one class, by the proof in [minimum.md](minimum.md). This applies to the labels in the full T0 basis, whether or not they also touch a row outside D. In the left-to-right count a crossing is charged once to this total if either of its two fragments meets such a central interval. A fragment of length at least three at a cut meets the central interval. The reverse count charges at the other end of any crossing with two central fragments.

## Finite replay

Run in this directory with a C++17 compiler and Python 3.

```sh
bash check.sh
```

Enumerate all masks containing both endpoints and at least three interiors, all six blocks and four low bands. Permit inactive labels when they do not touch a nonlive row. A T0 basis has rank at most 211, the maximum number of labels meeting nine physical rows. There is a moving anchor outside E. With this anchor every interior except the possible marked coloop has width p+1 or less, including the anchor. The exceptional one has width H on labels avoiding this anchor. Thus use
$$
 11p\le (h-1)(p+1)+H+20+2(p+a+5)+20+17.
$$
The allowances are for the anchor's two cuts, one crossing into each endpoint and the outer cuts. If E is empty, H is at least p+1. Starting at $p=7a+4$, stop at the first failure since the right hand side grows by at most nine per step.

For each permitted E the preliminary transfer in [anchors.cpp](anchors.cpp) allows p+1 on every other interior and uses just the anchor bounds and the endpoint cap. It requires three possible anchors. The detailed transfer enumerates D, C and b as above, and applies the unconditional bounds and central-label count. It requires at least three passing anchors in the union, at least two in $C\cup D$ and at least two in $E\cup D\cup N'$ with $N'=N$ when $\ell>0$ and empty otherwise. All actual choices survive either transfer.

The state of the transfer consists of a crossing bit and an upper limit for the number of central labels. For each row and choice of cuts, the cheapest exterior costs among complete labels maximize the possible count at fixed width. A crossing is counted once in the rank and each fragment is charged to every cap applicable on its row. A crossing into an endpoint is omitted only from its last-stage cap. For the anchor's own conditional caps omit its selected crossings on both adjacent rows. The independent control builds every lane from the absolute scalar slot index, reverses the direction, reconstructs charges and enumerates classifications in a different order.

The two replays agree on 54 assignments. In 24 cases there are just two members of C, one marked, and no duplicates. The chosen rank is three. Both members of C and both endpoints must move on the opposite sign. Apply [the two-mover count](twoedge.md#two-or-three-common-interiors). The other 30 assignments all have block 28, band zero, all nine rows live, a equal to two and p equal to 22. Each has one duplicate pair, one marked coloop, and four fixed interiors since $\ell=0$. Apply the fixed-interior argument of [projections/minimum.md](../projections/minimum.md). With their addresses deleted, the two chosen basis rows and the positive endpoint increment still force 20 dimensions in the supported intersection. The chosen P has dimension at most 25. Its restriction to the eight positions of any one of the fixed interiors has dimension at most five. It is known from L and at most $2(a+1)=6$ T0 labels of the basis rows and one endpoint. The fixed-row test therefore gives cap $6+\lfloor(6+20)/10\rfloor=8$ on each of those four whole rows.

Both duplicate rows move on at least one sign since the union needs all three available movers. Choose one as anchor. The exceptional coloop can share at most one cut with it, and $H=69$. Hence
$$
 242=11p\le4\cdot8+2\cdot15+69+10+2\cdot29+20+17=236.
$$
This excludes the last assignments.

## Error charges

The rank tests use the block, band, live mask, T0 rank sign, tested sign, anchor, next row, one of 128 interior basis choices, one of three additional endpoint choices or none counted together, and at most 64 kinds of space or partner. The anchor-first priority and the retained basis are deterministic once specified. These give fewer than $2^{42}$ one-sign equations costing at most $2^{-137}$ each. The fixed-row projected-half test is covered by the same count at below $2^{-3645}$ each, including its sparse union. Use the original selection multiplier $251/250$. The circuit, strip and coloop comparisons keep their original prices. The hypothetical label, marking and ordinary-row masks of the transfer select no additional observed equations.
