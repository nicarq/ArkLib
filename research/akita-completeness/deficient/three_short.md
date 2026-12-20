# A miss needs at least three interior dependencies on each sign

At zero remaining rank use the same honest experiment and counted comparisons as `thin.md`. A miss requires eight or nine live rows, at least one varying interior, and on **both** big signs
$$
                            f_s\le h-3 ,
$$
where h is the number of live interiors and the ranks are taken modulo the observed local T0 space before exposing the active target. This note proves the remaining nine-row case. Run `python3 -B three_short.py` beside `thin.py`, `two_short.py` and `check.py`.

## Starting projection

Take a chosen sign of rank five on the seven interiors. The opposite interior rank g is at most five. Work with the directions given z. Write $P_s$ for the span of L and all nine T1 rows on sign s, and $W_s=P_s\cap Z_K$. All signs on the row spaces use the same dual convention. A coloop below means an interior free on a sign relative to all **other interiors**. Use $p=\max(\dim L_+,\dim L_-)$, $o=\min_s\dim(L_s|_{K^c})$ and $H=64+o$.

By `thin.md` there is a set G of six interiors containing a chosen-sign basis, with full 48-position projection from W on each sign. If an interior is fixed on both signs we can require this for W with its eight positions deleted. Indeed integrate over the affine kernel after all T1 products are held. The fixed products contribute known pullbacks at z. Necessary equations on the other positions are unchanged except for a constant, and their direction is now $P_s\cap Z_V$ where V deletes these positions. If no such translate exists the character average vanishes. Apply the proof of `thin.md` with this space throughout. Its tests with a missing equation use only the varying terms. In particular a missing coefficient on a singleton fixed product is still a singleton of the first type, and any independent subset on one sign contains no fixed product. All the same rank lower bounds still apply, including the projection onto endpoints alone after the interiors. Thus there is at most one fixed interior, and G avoids it.

Use this choice of W, including the deletion when applicable, until the fixed case is excluded. A cap called ordinary is $p+1$ known before reading any T0 values. This cap applies to any row inactive on either sign. It also applies to a coloop on whose sign both endpoints are constant when that row varies alone, by `two_lifts.md`. For a pair satisfying the local monomial condition on just one sign, use the duplicate cap of `thin.md` after the partner has been read.

### A missing interior equation

If every interior varies on at least one sign, `interior_projection.md` gives a missing equation on the seven interiors, on at least one projected sign. Let S be its nonzero row support. No element of S is free on either sign given the other products in S by the sibling argument of `two_short.md`. Also, every member i active on both signs must have a **common parallel** in S, meaning another member active on both signs and proportional on both. To prove this, choose a basis of the chosen sign containing i. Give its other members one group and each of the two omitted elements its own group, retaining only the members of S. Each group leaves i free on some sign in the absence of a common parallel. The target half with a nonzero coefficient has its sibling as a fourth group. The one-pivot argument of `interior_projection.md` applies.

Write D for the union of chosen-sign interior circuits. Its nullity is two and every row outside D is a coloop. If S has nullity one, it is a circuit, since no member is free in it. The one-circuit argument of `two_short.md` makes it a singleton fixed on both signs, a set of at least two rows inactive on the opposite sign or a local duplicate pair active on both. If S has nullity two it equals D, since its two dependencies span all dependencies and it contains no coloop.

### Pair tests used below

When an endpoint is parallel to an interior i on both signs, its retained half is that of an affine unit multiple of the whole i. A monomial unit gives the hit bound of `monomial_graph.md` unless the endpoint has the local duplicate cap after i. A nonmonomial unit uses the split in `interior_projection.md`. This applies when i is free on both signs after all other rows in the equation are held.

The same alternatives apply with **two groups** of other rows, each leaving i free on both signs. For a monomial, use `two_groups.md`, keeping only the endpoint half of the output. The selected 256 positions, or 128 in the paired case, are unchanged. For a nonmonomial, merge each group with one of the two groups of input coordinates of the split. Each original group allows arbitrary input changes before imposing its assigned input coordinates. The third group is the output complement. Use the same argument when both members of the pair are whole interiors.

## First remove any endpoint increment

No endpoint can be a coloop relative to all other products on one sign by the disjoint-lift test. Any positive endpoint increment after the interiors is therefore one and uses both endpoints. Suppose it occurs on either sign. Hold all interiors. The retained endpoints on that sign are then affine copies under a nonzero field multiplier. For a nonmonomial multiplier the three-group endpoint split gives all eight endpoint positions in $P_s\cap Z_E$ on each sign, with E the endpoint addresses. For a monomial the same follows by the offset test unless one endpoint has the local duplicate cap after the other. Indeed the residual change on the varying sign is a scalar monomial. If the corresponding row difference, including the retained-half scalings, lies outside their local T0 space on that sign, the offset has the required uniform marginal before holding the interiors. Otherwise the local cap is valid in both orientations. The argument averages only after the pointwise bound as in `monomial_graph.md`.

For a local duplicate the G projection and the four endpoint positions from the increment give $p-o\ge46$. The first endpoint has conditional cap $p+10$ after the interiors and the second the duplicate cap. `increment` excludes all these cases.

For the full eight endpoint positions $p-o\ge50$, and $p-o\ge51$ if the chosen sign had increment zero. The endpoint cap on the chosen sign is now at most $p+6$. Indeed the intersection with E before adding the endpoints has dimension at least seven. The earlier reverse endpoint test puts their rows in that known space enlarged by $Z_E$. The count leaves only $p-o=50$, requiring increment one on the chosen sign. These four records do not permit even one ordinary or duplicate interior. There is no fixed interior. The missing equation just proved must have support D and every element of D has a common parallel. A projective class of b parallel vectors contributes at least $b-1$ to nullity. Thus $|D|\le4$, leaving at least three coloops. With increment one, at most one coloop occurs in the relation expressing the second endpoint from the first and the interiors by `two_short.md`. Every other coloop is ordinary, a contradiction.

Henceforth both endpoint increments are zero. A full 56-dimensional bound on W on both signs is also impossible by the same $p-o\ge51$ test, with endpoint cap at most $p+5$.

## Two dimension ranges

Set $c=1$ if both W dimensions are at least 52, and $c=0$ otherwise. The following bounds apply, with $\delta=p-o-43-4c$:
$$
 \dim W_s\ge48+4c,\qquad
 \delta\ge0,\qquad g\ge5-\delta,\qquad 11p\le9H+17 .
$$
Endpoint cap after all interiors is $p+5$ if $c=1$. When $c=0$ each endpoint on the chosen sign is zero or parallel to some member of G. Indeed a nonzero endpoint without such a parallel uses at least two terms of a basis in G. Split the basis into two groups each omitting one supported index and use the sixth interior separately. Each group leaves the retained endpoint free and the endpoint adds four positions to G, a contradiction. This gives endpoint cap $p+1$ after all interiors. The same argument applies on any sign with G of rank five.

On either sign at $c=0$, an endpoint can involve at most one coloop. If a supported coloop is outside G the endpoint is free with G held. If two are in G, separate them in two groups, again giving four more positions. Thus at most two coloops on that sign lack the ordinary cap.

On the chosen sign with $c=1$ every coloop belongs to G. At most **three** coloops can occur in the two endpoints together outside the endpoint duplicate case.

* If each endpoint uses at least two coloops and the endpoints are independent, test each with G split in two groups separating its two supported coloops, and with the other endpoint in a third group. This gives the excluded 56-dimensional projection. If instead they are parallel, merge the G groups with the endpoint split, or apply `two_groups.md`, giving the same projection unless an endpoint has the local duplicate cap.
* If one endpoint touches at most one coloop, three uses of coloops by the other endpoint give three disjoint lifts, since at most one also moves its partner. The first endpoint can thus use at most one and the second at most two. When three distinct coloops occur they are each used by just one endpoint.

This also holds on the opposite sign when the specified coloops belong to G. The argument for three specified coloops needs no claim about the other rows. In particular, if each endpoint uses at least two of the three, the first alternative applies. If one uses at most one of the three, the second proves they must be split two and one. For $c=0$ with two marked coloops there is likewise exactly one endpoint per coloop.

A coloop marked by exactly one endpoint admits conditional cap $p+8$ if placed after all other interiors, by (1) of `thin.md`. If inactive on the other sign it already has cap p. When a coloop i on both signs is marked at $c=0$, the endpoint E using it on the chosen sign is parallel to i there. If i is active on both signs and E is free on the opposite sign with i held, use the two groups $G\setminus\{i\}$ and $\{i\}$. If E is zero on the opposite sign split i into its two sibling groups and use the remaining G as the third group. Thus a missing projection must have E parallel to i on both signs. Apply the pair test above after fixing the other members of G. This gives either a further projection or the endpoint duplicate cap. We will use this where at least one ordinary interior is known, which rules out that endpoint cap.

## How the arithmetic is checked

The script uses the exact transfer over consecutive row boundaries in `thin.py`. The arguments of `fits` assign priority zero to all interiors except a stated first and second later set. Endpoints have priority three with a possible local duplicate at four. For every such choice the T0 sign of rank p has a deterministic extension basis. Each fragment pays its cap within the group first touching the label. Outside K all fragments pay, regardless of priority. In particular the initial test also imposes H on all rows at once.

If all the members of a basis of size r on a sign are in an earlier group, every remaining interior on that sign has conditional cap $p+r$. This is `basis_after`. One may put further ordinary interiors into the earlier group. The following are numerical consequences of `rich`.

* There can be at most $3-c$ ordinary interiors. Equality requires $\delta=0$. An endpoint with duplicate cap after the interiors requires $c=0$ and no ordinary interior.
* If i has the local duplicate cap after a partner parallel to it modulo L on the chosen sign, read i after all other interiors. Deleting i preserves the chosen rank. Then $c=0$ and there can be no other ordinary interior. Among the six others at most two choices of j allow cap $p+5$ after the first five and before i. Their unique chosen-sign circuit must be among these two choices. At least three of the five rows other than i and its partner are then coloops of the seven, since adding i only duplicates its partner. At most two are used by endpoints, contradicting the absence of any other ordinary interior.
* Two rows inactive on the opposite sign give two ordinary interiors. At $g=5$ the five remaining rows are opposite coloops. For $c=0$ at least three more are ordinary. For $c=1$ at least one more is ordinary by the four-coloop bound of `two_short.md`. Both violate the numerical limits. For $g<5$ the checker tries all bases on the chosen sign and on the opposite sign, excluding the two inactive rows from the opposite basis. Only $c=0,g=4$ can remain. There are at most two possible deletions from the other five on the opposite sign, so at least three are opposite coloops. At least one is ordinary, forcing three ordinary interiors and $\delta=0$, incompatible with $g=4$. Rank zero would give seven ordinary interiors directly.

The arithmetic does not assume that a row is active on both signs merely because it has a nonzero fixed prefix. The ranks concern only its direction modulo L.

## A fixed interior

Suppose k is fixed on both signs. Delete its eight positions to obtain V as in the starting projection. Then $|V|=56$ and the six other interiors are G. The unconditional cap for k is p. For an interior basis A of rank r on either sign, the rank of P off V on that sign is at most
$$
                   p+r-48-4c .
$$
The rank of L off V is at least o. Select a subset B of A spanning the additional rank off V and enlarge it to size $\min(r,\delta+r-5)$. After B is read the members of $A\setminus B$ on this sign lie in the **known** space $L_s+\operatorname{span}(B_{B,s})+Z_V$ of dimension at most
$$
                   56+p+r-48-4c=p+r+8-4c .
$$
The others in G then have cap $p+r$. In `fixed` the function `possible` tries these priorities and also tests the whole basis first with H, then the remaining interiors.

On the chosen sign the one relation of G has support T. Every member of T must admit deletion by `possible(5)`. The script leaves 52 initial records, all at $c=0$. Mark up to two elements M of G, one per nonzero endpoint to which it is parallel on the chosen sign. Outside T each unmarked row is ordinary. If $|T|\ge5$ and at least four members of T are unmarked, these unmarked members are ordinary as well. Indeed any four are independent. Each can vary with any one of the other three as sole companion, fixing both endpoints. Use `two_lifts.md`. If there are two marks, each marked coloop admits the single-endpoint conditional cap.

The remaining 25 choices all have $|T|=4$, M exactly the two coloops, and $\delta=2$. No marked row can have ordinary cap. The opposite sign fails `possible(3)` and `possible(4)`, so $g=5$. The same count applies on that sign. Consequently each endpoint is parallel to a coloop on each sign. Let i be its chosen-sign coloop. If it is independent of i on the opposite sign it adds four positions to G using the groups $G\setminus\{i\}$ and $\{i\}$. Otherwise the opposite coloop to which it is parallel must be i itself, because a coloop has no parallel. Now i is a coloop on both signs and the pair test applies. The endpoint duplicate alternative is impossible because k is ordinary. This rules out the fixed case.

## The possible supports on seven varying interiors

There is now no fixed interior, no local duplicate pair varying on both signs and no pair inactive on the opposite sign. The missing-equation support must therefore equal D by the starting argument. The following list is exhaustive.

* Two chosen-sign loops would use both dependencies. Both are ordinary, and at most three of the remaining five coloops can be marked. This exceeds the ordinary-row limit. If there is one loop, the other circuit needs two or more elements. Except for at most one row inactive on the opposite sign, its elements vary on both signs. Every such element requires a common parallel, so the circuit is a pair of two such elements. The loop must be parallel to them on the opposite sign, since otherwise it is free on that sign relative to D.
* With no chosen-sign loop there is at most one row of D inactive on the opposite sign. Partition the rows active on both into their common-parallel classes, each of size at least two. The sum of the class sizes less one per class is at most two by nullity. If this sum is one there is just a pair, and the extra member of D must be the row inactive on the opposite sign. If the sum is two, all dependencies lie within the classes and D is a triple or two pairs.

Thus $d=|D|$ is three or four. Its chosen rank is $d-2$. At d three it has opposite rank one. At d four, if the opposite pair directions were independent, hold one pair and vary the other. The latter consists of two whole products related by a unit multiplier with both input signs free. The pair test covers the equation unless a duplicate cap applies. Hence the opposite rank on D is again one.

## Last count and common coloops

Let R be the $7-d$ chosen-sign coloops. Mark only the members active on both signs and used by at least one endpoint on the chosen sign. If $g=8-d$, R consists of opposite coloops as well, since D has opposite rank one. In that case keep a mark only when the row also appears in an endpoint on the opposite sign. Unmarked R rows have ordinary cap. At $c=0,g=8-d$ there is at least one such row since R has at least three members. Any marked row would therefore give the two-sign coloop comparison above. With no marks the ordinary count contradicts its limit or $g\ge5-\delta$. This excludes that case.

In `rich` take `low` to consist of the unmarked rows of R and any member of D inactive on at least one sign. At d three there can be at most one such member. At d four there is none. The variable `exceptional` is the marked subset of R. With $2+c$ marks test the conditional cap $p+8$ on each separately. Among the possible two-row deletions from D, at least three are bases at d three with no inactive member, and at least two are bases with one inactive member. At d four the four cross-pair deletions give bases. These are the `needed` tests. On the opposite sign choose $g-1$ rows of R independent modulo the rank-one image of D. Each doubly active member of D can complete this same subset to a basis of size g. The final loop tests every such possibility.

The count leaves exactly the following triples of block, band and support, with $c=1$, $g=8-d$ and three marks in each.

| Block | Band | D | o | p |
|---:|---:|---|---:|---:|
| 27 | 0 | 2, 3, 5, 6 | 16 | 64 |
| 27 | 3 | 2, 3, 5, 6 | 16 | 64 |
| 28 | 0 | 2, 5, 7 | 7 | 54 |

All three marked coloops belong to G and are marked on **both** signs. On each sign separately, the endpoint restrictions split these marks two and one. On the chosen sign write E for the endpoint using one mark i, and F for the other using the two remaining marks. F can be tested with G in two groups and E by itself, since E and F are independent on this sign.

If E is not parallel to i on both signs, then on at least one sign it is nonzero and independent of i, since each endpoint has a mark on each sign. Use $G\setminus\{i\}$, $\{i\}$ and $\{F\}$ as its groups. This yields the excluded full 56 positions. Otherwise E and i form a unit pair. F uses the other two marks on each sign, so i can vary freely on both signs with F held, and also with $G\setminus\{i\}$ held. The two-group pair test now gives all 56 positions or an endpoint duplicate cap. Both were excluded. This proves the claim.

## Costs

The 1,464 layout and outside choices and the possible ranks in `three_short.log` are deterministic tests. No probability is multiplied by the number of feasible masks or basis extensions in these counts. Use the priority union of `thin.md` for these known spaces, allowing an additional choice of the deleted row and tested sign. This remains below $2^{53}$ applications of `one_sign.md` at $2^{-137}$ each. The common-coloop argument uses the monomial comparison of `two_groups.md` and its stated cost, in addition to the earlier comparison families. Its finite slope union already allows either row order, shape and sign. The fourth-root moment bound covers all groups and equations for any chosen assignment by dropping the indicator after obtaining the envelope. All weights continue to be integrated on the original shared tape before passing selection.
