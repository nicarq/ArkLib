# One surviving direction and at least six moving halves

Use the honest setup and notation of `rankone.md` and `joint.md`. If one direction remains after z and $U_K$ and it moves at least six retained halves, a miss requires a low band, eight or nine live rows and
$$
                    2\le f,g\le h-3.
$$
The remaining possibilities have $(n,e,h)=(8,1,7),(8,2,6),(9,2,7)$. Both earlier ranks can still be two. This gives necessary conditions only.

The proof reuses the **comparisons before exposing the target** and the rank-independent packing checks of `deficient/interior_projection.md`, `deficient/two_short.md`, `deficient/thin.md` and `deficient/three_short.md`. The first two notes of this supplement already give $n\ge8$ and $\min(f,g)\ge2$. Here we prove the upper bounds. Run `python3 -B nearfull.py` beside `rankone.py` for the additional finite checks. This argument does not assume the rank-zero conclusion at rank one.

## Two different exterior budgets

Keep $+$ for the moving sign and $-$ for the frozen sign. The interior ranks are f and g and the endpoint increments are u and v respectively. Write
$$
 o=\dim(L_-|_{K^c}),\qquad H=k+o.
$$
Here o is the actual frozen exterior dimension. Only the frozen sign supplies the unconditional H and o caps on all selected T0 labels. If the two intersection spaces $W_s=P_s\cap Z_K$ each have dimension at least r, then
$$
          p-o\ge r-g-v,\qquad p+f+u-1\ge r.
$$
These inequalities still hold if r is proved after deleting fixed positions.

Let i be any interior moving after $U_K$. On the surviving sign the restriction of P outside K is the restriction of $L_++\operatorname{span}(B_{i,+})$ there. The space on the right is known after observing the T0 labels meeting i. Its exterior dimension is at most
$$
                        q_*=p+f+u-r .
$$
Take the independent T0 basis by priority as in `rankone.md`, putting those labels first. In every row charge **all** exterior slots to o and charge exterior slots of labels avoiding i to $q_*$. The latter labels are independent after i. Retain any unconditional width caps on all selected slots, even in the first group when i receives priority within it. Conditional caps after that group charge only new labels. The separate tests concern the same deterministic basis. This argument does not require $q_*\ge o$.

Every interior basis on the surviving sign contains a moving member, and **every** moving member must work as the first priority in a separate test of that same basis. Also each moving row occurs in some such basis. Thus allowed anchor sets can rule out a proposed basis, or a proposed family of bases, even when each has at least one allowed anchor.

## Full projection onto the interior coordinates

Suppose all $8h$ interior coordinates have full projection on each sign. The endpoint restriction supplies a further $4U$ disjoint dimensions, where $U=\max(u,v)$. Thus $p-o\ge7h+3U$. This is exactly the initial packing inequality in `deficient/interior_projection.md`, now obtained from the frozen sign. Its tests exclude eight rows. The nine-row scan in `all_interiors` uses $o\le(9\cdot64+17-11\cdot49)/2$, then $p<52+o$ gives $U=0$. The endpoint cap $p+7$ leaves 30 layouts with ranks. If both signs have rank seven the proof in that note applies unchanged. Its endpoint comparisons are at z and its counts require only H and o.

For either sign of rank less than seven read an interior basis of size a first. Every other row then has cap $p+a$. On the frozen sign impose $p-o\ge56-a$. On the moving sign use $q_*=p+a-56$ for each candidate moving anchor. Take the union of possible anchors as above. The only remaining smaller rank is six in block 28. Bands 0 and 3 allow $p=66$ with $o=16$ or 17. The moving sign also allows band 0 with $(o,p)=(6,55)$ or $(8,57)$. On either sign of rank six the possible deletions are among 2, 5 and 6. Thus rows 3, 4 and 7 are coloops on such a sign, meaning they can vary given all other interiors. They are also coloops on any rank-seven sign.

Choose a rank-six sign. If one of these three rows is absent from both endpoint expansions, it can vary alone there. The no-companion case of `deficient/two_lifts.md` gives unconditional cap $p+1$. The checker excludes this for every deletion, taking a basis first with that smaller cap on the specified row and then charging $p+6$ on the rest. Consequently one endpoint uses two of the three coloops. Split the interiors into two groups each omitting a different one of them. The endpoint test adds four positions, requiring $p-o\ge60-7=53$. This contradicts the scan. Full interior projection is therefore impossible, and in particular neither interior rank equals h by the sibling argument.

## One or two dependencies

Choose a sign of largest interior rank a. Break ties by largest endpoint increment w. If the projections on both signs have dimension at least $8a+4c$ then
$$
             p-o\ge7a+4c-w,
$$
since $g+v\le a+w$. The endpoint cap from the chosen sign is at most $p+a+5w$ after the interiors. Here an endpoint increment is at most one, possible only with both endpoints live. Otherwise an endpoint would vary alone before the target, covered by `deficient/disjoint_lifts.md` at any remaining rank.

If $a=h-1$, use the unique dependence in `deficient/two_short.md`. There is a missing interior equation by the preceding section. The sibling, pair, local duplicate and coloop tests there concern the affine law at z. Its packing uses the weaker inequality $p-o\ge7a+4c-U$ and endpoint cap $p+a+5U$, together with H and o. These are all available here. Its exclusions therefore apply.

Now let $a=h-2$. To force an extra full projected set of size $a+1$, apply the circuit and endpoint argument of `deficient/thin.md`. That proof through its first packing and exact reordering uses precisely the displayed inequality with w, the endpoint cap above and the unconditional H and o. Its only further use of a lower bound on the exterior dimension on the opposite sign is at the six equality layouts of `thin.log`. We check these next.

In these six layouts $h=7$, $a=5$, $w=0$, $p-o=43$, both intersections have dimension at least 48 and four chosen-sign coloops lack the ordinary cap $p+1$. The union D of chosen-sign circuits has at least two and at most three members. There are no local duplicates and all of D is inactive on the opposite sign.

* If $|D|=2$, both rows are loops on the chosen sign and fixed on both signs. Delete their sixteen addresses, leaving V of size 48. As in `deficient/thin.md`, fixed terms only translate the pullback, so the full 48-dimensional intersection still holds in $Z_V$. The frozen exterior rank off V of P is at most $p+5-48=o$, using $g+v\le5$. The frozen L already has rank at least o there. Hence every frozen row lies in the known $L_-+Z_V$ of dimension at most $48+o$. This contradicts $11p\le9(48+o)+17$ in each equality layout.
* If $|D|=3$, only four rows can vary on the opposite sign. If that sign is frozen its total increment is at least five by $p-o=43$. If it is moving and $f+u<5$, use `equality`. Give D unconditional cap p, use a moving-side basis A in the four other interiors and charge $p+f$ after A and $p+5$ on endpoints after all interiors. Test all first anchors in A with $q_*=p+f+u-48$. The union has fewer than two possible moving rows in every case. In the remaining case the opposite sign has interior rank four and endpoint increment one. As in the equality argument of `deficient/thin.md`, all four are opposite coloops, at most one is used in the endpoint relation, and the others are ordinary. This contradicts the four required exceptions.

Thus an extra full projection is necessary. With eight rows the bound $p-o\ge7a+8+3w$ and the same caps suffice by `deficient/eight_more.py`. At nine rows take G of size six with projection onto its 48 positions on both signs and containing a chosen-sign basis. The argument allowing fixed products to be deleted in `deficient/three_short.md` applies here too. The same lower bounds hold on the smaller support, and exterior estimates remain valid since the smaller support lies in K. At most one fixed interior is possible and any such row lies outside G.

## The nine-row case with six projected interiors

We detail the changes to `deficient/three_short.md`, where the opposite rank was also bounded from below by using the smaller exterior dimension. The argument excluding an endpoint increment uses $p-o\ge46$ for one endpoint projection and $p-o\ge50$ for two. If the chosen sign has zero increment the latter bound becomes 51 by the tie rule. Its remaining projection, three-lift and duplicate arguments and the arithmetic `Record.increment` therefore apply. Hence $u=v=0$. A 56-dimensional intersection on both signs is also excluded by the same count with $p-o\ge51$.

Set $c=1$ when both intersection dimensions are at least 52, otherwise zero. Use the support with any fixed interior removed here. Put
$$
    \delta=p-o-43-4c,\qquad r=48+4c,\qquad g\ge5-\delta,\qquad q_*=p+f-r.
$$
Choose the frozen sign first in an exact tie. We have $\delta\ge0$, $q_*\ge1$. The endpoint cap is $p+1+4c$ after all interiors. At $c=0$ each endpoint on the chosen sign is zero or parallel to some member of G by the group test there. The ordinary cap, coloop and local-pair arguments of that note still hold. In particular there are at most $3-c$ ordinary rows, equality requires $\delta=0$, and an endpoint duplicate is impossible in the presence of any ordinary row. The count separating two rows inactive on the opposite sign, the fixed-row test and the last family of possible supports need attention.

### One fixed interior k

Recheck this case for all f and g in `fixed`. Let V delete the eight positions of k. For a frozen basis A of size g the rank off V of P is at most $p+g-r$. The frozen L contributes at least o. Thus some $B\subseteq A$ of size $\min(g,\delta+g-5)$ spans all additional rank off V, after padding. Read k with B, then $A\setminus B$ with cap $p+g+8-4c$ from $L_-+\operatorname{span}(B_{i,-}:i\in B)+Z_V$. The remaining interiors have cap $p+g$. Test the whole frozen basis first as well. For a moving basis of size f use the latter order with $p+f$ and each possible first anchor with $q_*$. The fixed row always has unconditional cap p. Both signs must admit bases and at least two anchors must remain possible.

This leaves 62 initial choices, all with $c=0$. For the chosen sign the relation support T within G is contained in the union of possible single deletions. Mark one member of G for each endpoint parallel to it. Use the tests of the fixed case in `deficient/three_short.md`. Each unmarked row outside T is ordinary. If $|T|\ge5$ and four members are unmarked, the unmarked members are ordinary by interchangeable companions. With two marks test the single-endpoint cap $p+8$ on each marked coloop. The remaining 26 choices have $g=5$, $|T|=4$, $\delta=2$ and the two marks exactly the coloops in G. Neither mark permits the ordinary cap.

For a marked i its endpoint is parallel to i on **both** signs. Indeed if it is free on the moving sign given i, use the groups $G\setminus\{i\}$ and $\{i\}$. If zero there, use the two sibling halves of i and the remainder separately. Both outcomes would add four positions. Here i varies on both signs because it lacks the ordinary cap.

In 25 choices $f=5$. Consider the single moving-sign relation S within G. For either mark i, split the other members of G into two groups leaving i free on that sign. This is possible when i is a coloop or when $i\in S$ and $|S|\ge3$, by separating two other supported members. Each group leaves i free also on the frozen sign. The pair test in `deficient/two_groups.md` and the nonmonomial split in `deficient/three_short.md` then add the endpoint or give a local duplicate, both excluded. The only remaining possibility is that S consists of the two marks. All four other rows are now moving-sign coloops absent from the endpoints and hence ordinary, too many.

The last choice has $(b,\mathrm{band},o,p)=(28,0,6,51)$, $f=4$, $k=2$ and marks 1 and 4. Every feasible moving basis contains 7. As a moving-sign coloop absent from both endpoint expansions it is ordinary. The count excludes the ordinary cap there.

### No fixed interior

For $f\ge5-\delta$ the original lower bounds hold on both signs. From this point the inactive-pair and support counts of `deficient/three_short.md` apply directly in that range. For $f<5-\delta$ the chosen sign is necessarily frozen. Recheck the missing range in `varying`, putting $q_*$ on exterior slots avoiding the first moving anchor. There are 105 initial records after requiring two potential anchors.

One extra test uses the set M of interiors moving after K. A row outside M restricts off K to the known space $L_+|_{K^c}$. Its dimension is at most $q_*-1$, because the moving post-target rank is one. The unconditional [one-sign test](../deficient/one_sign.md) therefore bounds **all** its exterior slots by $q_*-1$ in any independent label set. Use this bound together with the cap $q_*$ on labels avoiding the chosen anchor. For a proposed basis B at least one member must move. Apply the anchor test with each member of $B\cap M$ as the first label group, giving every interior outside B the cap $p+f$ after B. The space for the unconditional bound depends only on the original input, independent of M.

For two interiors inactive on the moving sign, give both ordinary cap. Neither can occur in its basis. For each basis A among the other five test $p+f$ after A. At least $2-(5-f)$ moving members must lie in A and there must be at least one. Require at least two possible anchors in the union of these bases and a frozen basis passing the cap $p+5$ after it and the two ordinary rows.

When more than two candidate moving bases remain, test every possible M of size two among the five. In each of the four such trials no basis survives the extra test. Thus require at least three anchors in the union, restricting to bases with at least $\max(1,3-(5-f))$ possible moving members. After both branches together, the 15 remaining trials have $c=0$, $f=4$ and at most two candidate bases. At least three members are in both, hence are coloops. At most two such coloops are used in the endpoints by the endpoint argument of [the earlier count](../deficient/three_short.md) at $c=0$. Giving any one common coloop the ordinary cap prevents every possible moving basis from passing its anchor test. This excludes the pair even when $\delta=0$.

There is no other rank-dependent step before the final support count. Use the same D, R and marks as in the section on seven varying interiors there. In brief D is the union of frozen circuits, $d=|D|$ is three or four, D has rank one on the moving sign, and $R$ consists of the other $7-d$ rows. The set called `low` contains unmarked rows of R and members of D inactive on either sign. Give it ordinary cap. Use the same required number of two-row deletions from D giving frozen bases, the bounds on the number of marks and the single-endpoint conditional tests there. When $c=0$ and $f=8-d$, a mark is excluded by the common-coloop pair test in that note. We still count the case of **no** marks here.

Choose $f-1$ rows A of R independent modulo the image of D on the moving sign. Every $i\in D\setminus\mathrm{low}$ makes $A\cup\{i\}$ a basis. Each member of that basis failing as first anchor is forbidden to move after K. Take the union of these forbidden sets over every such i. If any member of $D\setminus\mathrm{low}$ is forbidden, all of them are, since they are nonzero and parallel on the moving sign. We require two potentially moving interiors outside the union. When there are exactly two, these give M. Apply the extra test to every basis just constructed. In the sole such trial at least one required basis fails. The last two records have block 27, bands 0 and 3, $o=17$, $p=64$, $D=\{2,3,5,6\}$, $c=1$, $f=4=8-d$ and three marks.

All three are common coloops marked on both signs. Use the last argument of `deficient/three_short.md`. On each sign the endpoint expansions split these three marks two and one. On the chosen sign write E for the endpoint using the single mark i and F for the other. F can be tested with G in two groups and E separately. If E is independent of i on either sign, test E with $G\setminus\{i\}$, i and F as three groups. Otherwise the pair E and i can use the two groups $G\setminus\{i\}$ and F, each leaving i free on both signs. The endpoint duplicate alternative is excluded by the $c=1$ count. Thus the full 56 positions are forced, which is impossible.

## Replay and error accounting

Run `python3 -B joint.py`, `python3 -B nearfull.py` and `python3 -B extra_controls.py` with `rankone.py` and `controls.py` present. The original layout replays listed in `deficient/README.md` supply the rank-independent counts invoked above. The independent checker reconstructs all physical columns and coarse rank profiles, verifies the distinct exterior runs, and checks the three critical extra layouts by enumerating boundary choices directly. The moving-anchor priority precedes its group for selecting the T0 basis. Its group still charges all slots when the cap is unconditional.

For the additional one-sign projection tests allow six blocks, ten bands, 512 masks, four sign pairs, nine rows, $6^9$ priority assignments and 4,096 spaces or exposure choices. To see the last allowance, use one of 128 interior subsets specifying known rows, and one of the nine possible deleted rows or none. The usual spaces are L plus the specified rows, optionally with $Z_K$, the deleted version $Z_V$ or $Z_E$. With no deleted row the local spaces of (1) of `rankone.md` use another 128 choices. The combined bound still fits 4,096 by reserving the deletion index only for $Z_V$. Each test uses its specified observation. One may separate the anchor as its own priority and select a basis by index. This is less than $2^{56}$ applications at $2^{-137}$ each and costs less than $2^{-81}$ after the $251/250$ selection factor.

The maximal-set local tests in `joint.md` use the same $2^{36}$ allowance at $2^{-3645}$ as in `rankone.md`, using T itself for the known projection. The marginal activation tests are priced in `joint.md`. The fixed-character envelopes, offsets, sibling, endpoint and other local tests retain their stated budgets in the referenced notes. Once their hypotheses are met the pointwise estimates allow the test to be chosen by the available directions. The finite monomial and offset unions still use the original tape marginal. No probability of a remaining profile is estimated here.
