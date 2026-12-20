# One more projected interior with one direction left

Use the honest law and notation in `transfer.md`. There are nine live rows, $a=\max(f,g)\in\{3,4\}$ and $m=a+1$. Here f is the moving interior rank and g the frozen interior rank, both **before** exposing the target. Write $b=\min(f,g)$. After exposure at least six halves move, so at least two interiors move. If exactly two interiors move, both endpoints also move.

Use modes 0 through 3 of `projections/groups.md`, and put
$$
 R=8m+4c,\qquad d_0=R-U-p+o.
$$
The unconditional exterior cap comes only from the frozen sign. Thus $g\ge d_0$. The scan of `successor.md` starts the smaller rank b at $\max(0,d_0)$. We first cover the omitted range, then justify the transfer within the scan.

## Below the old floor

If $b<d_0$, necessarily $f=b<d_0\le g=a$. Run `gap.py`. The coarse scan needs only $d_0\le a$. Require each sign to admit a basis in a maximum projected set, using `groups.start` separately. The only survivors have
$$
             f=a-1,\qquad d_0=a,\qquad U=0.
$$
There are 31 choices at rank three, all in mode zero. At rank four there are 135 in mode zero and 31 in mode one. The exterior cap after any moving anchor i is $q_*=p+f-R=o-1$ on all labels avoiding i, in addition to o on the full basis. This is the test of `lateone/nearfull.md`.

A jointly projected T maximal by inclusion spans both interior spaces. For any interior j outside it, a failed projection on $T\cup\{j\}$ yields a necessary equation involving j. If j is active on both signs it has a common parallel in T. Indeed extend j to a rank-a basis inside $T\cup\{j\}$. Group the remaining basis members together, give each of at most two omitted rows a singleton group and use the sibling of j as a fourth group. In the absence of a common parallel each of these groups permits the selected half to vary. Apply the one-pivot test of `deficient/interior_projection.md`. Consequently every omitted interior has cap $p+1$ after T, including those inactive on one sign.

For a maximum T in mode zero the following stronger cap applies to **all** rows outside T together. The endpoints add no directions. On one sign $\dim W_s<8m+4$, so every single retained half beyond T gives a missing equation using T and that half alone. The candidate W is known after just the T0 labels of T. Hold the labels of $T\cup\{j\}$ and the products of T. If the product j were free on either sign, its chosen half would be uniform, incurring the `deficient/halves.md` exception. As in `edge.md`, drop the events certifying T and the rank pattern before using this law. Hence on both signs
$$
                B_j\in L_{T\cup\{j\}}+\operatorname{span}(B_T).
$$
This space is known after the labels of T. Write $r_T$ for an upper bound on either T0 rank touching T, and d for the larger further T0 rank at j. Its dimension is at most $r_T+d+m$. For a doubly active interior, intersect on the rank-a sign with L plus its common parallel. For an endpoint, use L or L plus the single member of T supplied by the mode-zero split of `groups.md`. Each intersection loses at least $a-1$ dimensions since the local space maps onto the rank-a quotient modulo L. For an interior inactive on one sign, intersect on that sign with L, losing at least $f=a-1$. Thus the dimension is at most $r_T+d+2$ in all cases. The one-sign test gives the simultaneous first-touch cap
$$
           \min\left(p+1,\ x+\left\lfloor\frac{x+b_j(T)}{10}\right\rfloor\right),
           \qquad x=r_T+2.
$$
The cut loss $b_j(T)$ includes a possible outer cut and omits labels already held in T. All partner choices are specified by index at the earlier observation. In mode one use $x=r_T+m$ for omitted interiors by the original local test of `groups.md`. Give both endpoints cap $p+f$ since T spans the moving side and its endpoint increment is zero.

### Count below the floor

Read a candidate basis B first, then $T\setminus B$ with cap $p+|B|$. Bound $r_T$ by this prefix, then charge every remaining row in one group. In the moving basis test require some $i\in B$ to be a possible first anchor, with the second exterior bound on the prefix and the full basis. Every moving-sign basis must contain a moving row.

* In mode zero require a common maximum T with such a moving basis and a frozen basis passing the corresponding test with o alone. This excludes all 31 rank-three choices and 120 of the 135 rank-four choices. For the other 15 use the exterior segments of `larger.md` on the frozen sign. Try each retained shape. Repeat the original `known` and `projected` tests and the displayed local cap, recomputing the T prefix on that shape. Keep the earlier anchor requirement on the unrestricted geometry. The 703 shapes admit just 12 frozen extensions among the previous choices, none with a passing moving basis on the same T.
* In mode one use `groups.extensions` on both signs, including every size from a to m. For each of the 31 choices **every** common candidate T has size m, as checked in the replay. Rows outside the union of these sets are fixed on both signs. Otherwise a nonzero row could be extended to a true basis and then to a maximal projected set. Their whole-row cap p rules out every moving basis in 16 choices. In the other 15 take the union of possible anchors over all remaining moving bases and common projected extensions. In 14 choices it is empty and in one it has a single member. Every row moving after the target must occur in a basis on its moving sign and must pass that basis's anchor test. Even two moving interiors are therefore impossible.

## At or above the old floor

Here the smaller rank b is included in the scan of `successor.cpp`, where the variable called g represents b. For $a=3,4$ the coarse inequality gives $o\le137,98$ respectively, so its exterior loop suffices. For the known spaces, ordinary masks, exchanges, strip tests and exterior segments, use o and H only on the frozen sign as unconditional caps. They constrain independent T0 labels chosen on **either** sign. The projection and endpoint arguments take place at z. In particular the mode-one test for a missing equation on T and the endpoints needs deficiency on just one sign. The frozen bound $\dim W_-\le p+a-o$ in that mode suffices. All these tests transfer before any assumption that the two ranks agree.

The replay reaches 29 records. The assertion in `finish` gives $f=g=a$ and zero endpoint gain on both signs for **each**. It excludes all 885 tested two-sign local pairs. The ordinary set here means exactly the one in `successor.md`. Every marked row is active on both signs and cannot move alone on either sign. The intersection of surviving bases lies in every true basis on both signs.

### Mode zero

The 19 records with a forced common coloop use the common-coloop comparison of `groups.md`. A mark must be used by an endpoint, and the required two-sign local pair was excluded. For the other eight, the equal ranks matter. As in `successor.md`, the excess of nonordinary rows over m gives a common parallel pair x,y. Adjoin y to a rank-a basis containing x. The one-circuit test gives a projection of size $a+1$ since a local pair is excluded. This set spans **both** ranks a, so its only relation on each sign is the pair. There is a nonordinary i outside that pair within the set. A further common parallel of i would give an excluded pair comparison with the other members held. With no such parallel the missing equation for each omitted j cannot involve i by the pivot argument above. Every omitted j is therefore spanned without i on each sign, by the sibling test. Hence i is a common coloop. This contradiction needs no lower bound on the number of common coloops at entry.

### Mode one

Two records remain, in block 26 and bands 0 and 3 with $p=56,o=16$. In each there are three specified common coloops 1, 5 and 7 among the nonordinary rows. The frozen sign satisfies
$$
    44\le\dim W_- = \dim L_-+4-o\le44.
$$
Thus $\dim L_-=p$. No equality for the moving T0 rank is needed. A local monomial relation of the endpoints **on the frozen sign** would put both endpoints under the strip cap 15 on that same T0 sign of rank p. The whole-basis test in `finish` excludes this.

Let G be a maximum projected set, which contains the three common coloops. On the frozen sign both endpoints must use the three marks between them. If both use at least two marks, independent expansions give all eight endpoint positions by splitting G and holding the other endpoint in a third group. Proportional expansions give the same projection by the two-group comparison unless the frozen local relation holds. If one uses at most one mark, three uses by its partner would give three disjoint lifts. Thus the marks split two and one on the frozen sign. This argument requires **all three** specified common coloops. With just two, counting would not force an endpoint to use two marks. The mode-one replay explicitly tests for at least three before this step.

Call the singleton endpoint E, its mark i and the other endpoint F. This describes their use of the marks only. E may use other rows. Test F with G split to separate its two marks and with E in a third group. The endpoints are independent on the frozen sign. To test E, if it is independent of i on either sign use $G\setminus\{i\}$, $\{i\}$ and $\{F\}$. If E is zero on the moving sign, use the two siblings of i and $(G\setminus\{i\})\cup\{F\}$, since F does not use i on the frozen sign. In the remaining case E is parallel to i on both signs. F cannot be a nonzero multiple of i on the moving sign, since the two other common coloops could then move alone there. Thus $G\setminus\{i\}$ and $\{F\}$ each leave i free on both signs. The two-group pair test adds the endpoint half or forces an excluded local monomial relation on both signs. All successful projection alternatives require 48 positions, exceeding 44. **No endpoint split was imposed on the moving sign.**

## Replay and cost

Run `gap.py` with the `lateone`, `projections`, `deficient` and `edge.py` directories on PYTHONPATH. Use the preceding replays for the basic transfers, exterior segment count, comparisons and pair tests. The exterior-anchor order has at most four groups including the distinguished anchor. The new local intersections use T and a partner as in `successor.md`. Its allowance of $6\cdot4\cdot512\cdot6^9\cdot9\cdot4\cdot128^2\cdot1024<2^{67}$ one-sign tests at $2^{-137}$ each covers these choices, with fewer local half equations at $2^{-3645}$ each. Use the same earlier pointwise, marginal, strip and selection prices. The numerical enumeration adds no sampling law or conditioning on success.
