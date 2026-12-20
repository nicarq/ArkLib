# One additional projection at ranks three and four

Use the fixed honest proposal, the original K and the notation of `projections/groups.md`. At zero remaining rank and nine live rows, neither $(a,m)=(3,4)$ nor $(4,5)$ survives. Together with `singleton.md`, `larger.md`, `edge.md` and `projections/minimum.md` this leaves **only $m=a$ with $2\le a\le4$**. The [minimum case](equal.md) is excluded separately.

Run `bash check.sh` in this directory. It builds [the successor count](successor.cpp) and [the independent layout control](support_control.cpp) with C++17 and assertions enabled. Both use [the shape definitions](shapes.hpp). Use `successor.log` for the reference counts.

## Interior conditions

Let I be the seven interiors, E the two endpoints. Write $a,g$ for the larger and smaller interior ranks modulo L. Use $m=a+1$ throughout. Call an interior ordinary if it is inactive on at least one sign or if, on some sign, it can vary while all other products are held fixed. Such a row has unconditional cap $p+1$ by `deficient/two_lifts.md`. Let D be the ordinary set and $J=I\setminus D$. Every member of J varies on both signs. Two interiors parallel on both signs and nonzero there are called common parallels. Neither is ordinary.

Take any inclusion-maximal set T of interiors on which both $W_s=P_s\cap Z_K$ project fully. It spans both interior signs, and $a\le |T|\le m$. For every $j\in I\setminus T$ a projected equation on $T\cup\{j\}$ fails on some sign, in the sense that there is a nonzero equation necessary for the pullback to lie in the projected space. It must involve j. Let S be its support among those rows.

* No member of S is free on a sign given the others in S, by the sibling test in `deficient/two_short.md`.
* Every member of S active on both signs has a common parallel **in S**. Indeed for such a member i, extend i to a basis of $T\cup\{j\}$ on the rank-a sign. Give the rest of the basis one group, and each of the at most two omitted rows its own group, restricting to S. Without a common parallel each such group leaves i free on some sign. Use the sibling of the selected target half as a fourth group. This is the earlier one-pivot argument of `deficient/interior_projection.md`.

Consequently a member of J outside T is parallel on both signs to a member of T. It has conditional cap $p+1$ after T. An ordinary member outside T is necessarily inactive on a sign, since T spans both signs. In particular a row certified ordinary just by a lift cannot be treated as inactive unless it is outside a spanning set such as T.

## Intersections for the local caps

Use $s=|T|$. Let $r_T$ bound either rank of T0 labels meeting T. For any smaller observation U of previously held rows use $b_j(U)$ for an upper bound on slots of the new independent labels meeting j that lie outside j. `missing` sums the two possible losses, ignoring cuts already held or individually over the exterior budget. The exterior budgets are applied unconditionally on every chosen label set. Define
$$
                   C(x,j,U)=x+\left\lfloor\frac{x+b_j(U)}{10}\right\rfloor .
$$
If the tested space for j is known after U and has dimension at most $x+d$ on the event studied, with d the larger additional T0 label rank on either sign, the `groups.md` local argument gives $11d-b_j(U)\le x+d$. Thus $C(x,j,U)$ is a first-touch cap after U.

For the missing equation above, hold just the T0 labels touching $T\cup\{j\}$ and the products of T. The candidate projection from T is known, since T spans the interiors and the extra endpoint directions are supported on endpoint addresses modulo that span. The projected-half comparison of `deficient/halves.md` gives on at least one sign
$$
                       B_j\in L_{T\cup\{j\}}+\operatorname{span}(B_T).
$$
Here $L_U$ uses only labels touching U. Drop later conditions justifying the candidate before using the conditional uniform law. The displayed space is known after reading the labels of T. Its dimension is at most $r_T+d+s$. It maps onto the full interior span modulo L, of rank at least g. For $j\in J$ intersect this space with L plus the known common parallel in T, losing at least $g-1$ dimensions for positive g. Thus use $C(r_T+s-\max(0,g-1),j,T)$ for those rows. For the others the initial local cap uses $x=r_T+s$.

Use the four modes of `groups.md`. Two additional tests concern $s=m$.

### Mode zero

On at least one sign $\dim W<8m+4$. Each **single retained half** outside T has a necessary equation involving that half and only T besides it. As a half is uniform even if only one sign is free, the same local inclusion now holds on **both** signs. Thus for j in J use the intersection on the sign of rank a, giving $x=r_T+m-a+1$. For ordinary j use the inactive sign and intersect with L itself, giving $x=r_T+m-g$. For the endpoints use `edge.md` with $x=r_T+m-a+1$. The endpoints have no increment and are zero or parallel to a member of T on the sign of rank a. All omitted interiors and both endpoints can now be tested in the **same** priority group immediately after T.

### Mode one with $p+a-o<8m+8$

Here the endpoints have no increment. The W projection onto T and the two endpoints together is deficient on at least one sign. It is known from T. Choose a necessary equation. Its endpoint support F is nonempty. For every $j\in F$ put $U=T\cup(F\setminus\{j\})$. Hold the labels of $U\cup\{j\}$ and the products in U. As above a uniform half would give the comparison, so on both signs
$$
                    B_j\in L_{U\cup\{j\}}+\operatorname{span}(B_U).
$$
On the rank-a sign the endpoint is zero or parallel to one row in U. Otherwise, in a basis A inside T it uses at least two terms. Split A into two groups each omitting a supported term, give the remaining member of T its own group and, if present, put the other endpoint in a fourth group. Each leaves j free on this sign. The one-pivot test covers the equation. Intersecting with L or L plus the specified row therefore gives
$$
                       x=r_U+|U|-a+1 .
$$
Use also the cap $p+1$ after U. These tests do not force the other endpoint to be parallel to T when it is read first.

For a singleton F try either endpoint in the priority group just after T with the other endpoint at $p+a$. When both endpoints participate, require both orders. First take one endpoint in the group after T at $p+a$, then take the other with the displayed test. Compute $r_U$ on the prefix consisting of T and the first endpoint, excluding other rows. In both cases the exterior costs and all whole-row caps still apply. The code uses the conditional T0 tests separately for each specified order and each possible row of U.

## Deterministic count

`Test` uses the necessary rank and layout inequalities of `groups.md`,
$$
  8m+4c-u-g+o\le p,\qquad 11p\le9(64+o)+17,\qquad 0\le o\le192 .
$$
Here u is the larger endpoint increment. The four mode choices have $(u,c)=(0,0),(0,1),(1,1),(1,2)$, with the endpoint duplicate alternative in the third mode. `Costs.upper` is the two-cap transfer of `projections/minimum.cpp`. A selected crossing pays the unconditional caps in both rows and the conditional cap only where first touched, including both rows in case of a tie. For a prefix, set first-touch cap zero at all later rows while retaining their whole-row caps.

1. Try every block, band, exterior rank, p and mode in the indicated ranges. For each possible g, `possible` requires a size-m candidate T containing a basis on each sign, allowing different T for this first relaxation. This test uses the initial interior cap $C(r_T+s,j,T)$ and the endpoint conditions. No ordinary set is required yet.
2. Try all ordinary masks D. In `anchor` test every candidate interior basis A of either rank, both with the ordinary rows in the first group and with A alone first. All nonbasis interiors have cap $p+|A|$ after A. Try endpoints together with them at the conditional caps of `groups.md` and also test endpoints last. For each $A\subseteq T$ with $a\le|T|\le m$, `stage` uses A first, then $T\setminus A$, then the other interiors and the applicable endpoint orders above. Bound $r_T$ by the T prefix. All unconditional ordinary caps apply to every full T0 label basis.
3. `reduce` preserves every true basis and its actual maximal extensions. Each surviving basis needs such an extension. For every $j\in J\setminus A$, require a basis exchange. If none of A's extensions can contain j, the one-circuit test in `groups.md` requires a local duplicate with the exchanging partner. Test both directions with the duplicate cap after all other interiors and before endpoints, plus the whole-row caps below. Require all of J to occur in bases on each sign. Any maximal T must contain a basis on each sign and every member of $T\cap J$ must occur in such a basis inside T on each sign. At least one T of size m is required.
4. Mark rows absent from all possible bases on both signs fixed, and use cap p. For rows absent from the union of possible maximal sets use `singleton.md` with the maximum over surviving bases. Tightening these caps permits further applications of the basis and extension tests. All deletions preserve the true choices. In mode zero, on either sign at most two members of J can be coloops, since each endpoint uses at most one. An element of J forced to be a coloop on both signs requires a local endpoint pair by `groups.md`. The preliminary test tries a duplicate cap on either endpoint. The final test below is stronger.
5. For a local pair relation **on both signs**, `projections/strips.md` gives an unconditional cap of 15 on both rows on either T0 rank sign. In blocks 24 through 28 with $o<11$ the cap is four, since there are internal zeros. The enumeration skips this refinement in block 23. The preliminary interior pair test uses both caps. The preliminary common-coloop test may use just the endpoint's cap. No two-sign strip cap is imposed merely from an endpoint increment witnessed on one sign.

### The exterior in all four bands

In blocks 24 through 28 with $o<11$ use the support argument of `larger.md`. For an internal band the exterior has two intervals. There are at most four possible segments per row, extending inward from column zero, the two sides of K, and the edge at 256. Each is shorter than eleven, and the segments are disjoint. For an edge band only two are present. Determine their possible lengths by the actual eleven-slot cuts. `Shapes` tries all maxima $M_j$ for the four lengths across the rows, with zero allowed. Discard segments longer than their maximum. If a crossing loses one exterior fragment, the label in the neighboring row is unavailable as well.

With current upper lengths $w_{ij}$ in row i use exterior budget
$$
                       o_i=o-\max_j(M_j-w_{ij}).
$$
This follows by projection onto a longest segment, exactly as in `larger.md`. Remove any fragment longer than $o_i$ and repeat, rejecting choices that can no longer attain their required maxima. For a fixed layout the code may omit a resulting shape when another allows every segment of the first and weakly larger exterior budgets on every row. This only enlarges all label choices and caps. `create` implements the omitted labels by assigning prohibitive exterior cost and uses the transfer computed at $o_i$ on row i. The original H remains the full slot cap. Repeat the same tests on each retained shape. Larger exterior ranks and block 23 use the unrestricted transfer.

## Finishing the 29 records

The table counts numerical records, with a mask and a choice of exterior shape where applicable. `finish` checks $g=a$ and zero endpoint increment on every last record.

| a | m | Profiles | After the first basis test | Masks tried | After iteration | Final records | Further pair tests |
|---|---|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 45,008 | 435 | 41,748 | 688 | 26 | 780 |
| 4 | 5 | 14,560 | 482 | 25,850 | 694 | 3 | 105 |

For every unordered pair in J, and every pair of a member of J and an endpoint, impose the strip caps on **both whole rows throughout the calculation**. Recompute `Probe.init` with these extra caps, including all prefixes. All 885 tests fail. Hence no such two-sign local duplicate is possible. This is a separate use of the whole-row bound for each hypothetical pair. There is no need to assume that every tested pair is present simultaneously.

### Mode zero

Nineteen records force a member of J to be a coloop on both signs by intersecting the surviving bases. By the common-coloop argument in `groups.md` that row requires an endpoint duplicate, just excluded.

The other eight have at most one ordinary row, $a\ge3$, and $|J|>m$. Take any maximum projection. A member of J outside it requires a common parallel inside, as proved above. Call the pair x,y. Choose a rank-a basis A containing x. The set $G=A\cup\{y\}$ must project fully by the one-circuit argument, since the local duplicate possibility was excluded. It is a maximum. Both signs have rank a on G, and their only dependence there is the pair. There is at least one $i\in G\setminus\{x,y\}$ in J.

If an outside row j were a common parallel of i, hold $G\setminus\{i\}$. The product i is still free on both signs, with j its affine unit multiple. Any missing equation on $G\cup\{j\}$ involves j, so the pair test of `deficient/three_short.md` would cover it or require the excluded local duplicate. Every outside j therefore lacks that relation to i. No other member of G is parallel to i. The support condition at the start now prevents i from appearing in the missing equation for **any** outside j. Since j is not free on either sign given the other members of its support, its row on each sign lies in the span of $G\setminus\{i\}$ modulo L. Thus i is a coloop among **all** interiors on both signs. This again requires an endpoint duplicate.

### Mode one

The two remaining records are block 26, band 0 or 3, $p=56,o=16$, with rows 1, 5 and 7 forced to be common coloops in J. On each sign
$$
             44=8m+4\le\dim W_s\le\dim L_s+a-o\le44 .
$$
In particular both T0 ranks equal p. Even a local monomial relation between the two endpoints on just one sign permits the bound of 15 on both rows **on that T0 rank sign**. No prefix cap on the opposite rank sign is needed. With this common choice of rank p the whole-basis count alone fails, as checked in `finish`.

Apply the endpoint argument for three specified common coloops in `deficient/three_short.md`, with G now of size five and the excluded full endpoint projection having dimension $8m+8=48$. Every marked coloop here must be used on each sign, since it belongs to J. On either sign the two endpoints must split the three marks two and one. Indeed if both use at least two, independence permits testing each endpoint with G split in two groups and the other endpoint alone. Proportionality instead gives the two-group pair comparison or the just-excluded endpoint relation. If one uses at most one mark, three uses by the other give the three disjoint lifts. Thus the split is forced.

On the chosen sign let the first endpoint use just i of the three. The second endpoint is covered with two groups from G and the first endpoint alone. If the first endpoint is independent of i on the opposite sign, use $G\setminus\{i\}$, i and the second endpoint as groups. Otherwise it is parallel to i on both signs, since each endpoint uses a mark on both. The second endpoint then uses the other two marks on both signs. The first endpoint and i admit the two-group pair test with $G\setminus\{i\}$ and the second endpoint. The local duplicate alternative was excluded among the 885 tests. Thus the full endpoint projection would have dimension 48, a contradiction.

## Charges

Use the earlier fixed-character, endpoint, strip and local monomial prices, with the actual comparison chosen from the earlier directions. For the rank tests allow six blocks, four bands, 512 live masks, $6^9$ priority assignments, nine rows, four sign pairs, 128 choices each for A and T and 1,024 further space or partner choices. This gives fewer than $2^{67}$ uses of `deficient/one_sign.md` at $2^{-137}$ each and fewer local half equations at $2^{-3645}$ each. Priorities are counted by relative group order. The actual supports, extension bases and rank inputs for all these choices are deterministic from the fixed request and earlier observations. There is no probabilistic union over the trial numerical profiles, ordinary masks, segment maxima or available active-label patterns.
