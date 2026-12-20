# A surviving rank two needs a larger earlier interior rank

Use the [fixed honest request and shared ideal tape](../reverse/README.md#tests-before-observing-the-target) before selection, with the original proof size. In the low bands of blocks 23 through 28, suppose the two ranks after z and the active target entries are $(2,1)$ or $(2,2)$ in either order. **For a miss each sign of rank two must have had interior rank at least three just after z.** The result holds outside the comparisons and exceptions below. It makes no assumption on the rank of the opposite sign before the target entries. [Circuits](circuits.md) cover the high bands.

## Preserving the directions

Choose a large sign with post-target rank two and earlier interior rank $f=2$. Use [the notation for observations and projections](rankone.md). Write L for the dual span of the observed T0 labels, $P_0$ for L plus the interiors and P for the span with the endpoints also included. On the chosen sign put $u=\dim(P/P_0)$, $W=P\cap Z_K$ and $p=\max_\sigma\dim L_\sigma$. Here K is the actual set of live target addresses and E its endpoint addresses. The [live mask](../shifts/argument.md#which-rows-are-active) is fixed by the request and early coins outside the earlier activation exception.

The [endpoint comparison](../residualrank/split.md) gives $P\subseteq P_0+Z_E$. Thus the interiors still span the two remaining directions. Restriction off K preserves all of $P_0/L$ since its dimension is two before and after. In particular
$$
 P_0\cap Z_K=L\cap Z_K.
$$
At $u=0$ this identity fixes W before z. At positive u the projection of W on all interior addresses is still the projection of $L\cap Z_K$. In fact, write an element of W as an element of $P_0$ plus an endpoint vector. The first term then lies in $P_0\cap Z_K$. The opposite inclusion follows from $L\subseteq P$. This observation enables [the local missing-equation test](localwalk.md) on every subset of the indicated rows.

Use three modes by the [endpoint increment test](../deficient/three_short.md#first-remove-any-endpoint-increment).

| Mode c | u | Necessary information used |
|---:|---:|---|
| 0 | 0 | No extra kernel bound |
| 1 | 1 | Both endpoints live and a local monomial relation on the chosen sign |
| 2 | 1 | Both endpoints live and all eight endpoint directions in W |

For positive u both endpoints are required. On both signs at least $4c$ dimensions of the intersection are supported on E. In mode one the **joint** rank of the T0 labels meeting either endpoint is at most five on either sign, by the [local endpoint path](smaller.md#pair-bounds). In either positive mode, $\dim(L\cap Z_E)\ge4c-1$ on the chosen sign since adding the endpoints gains only one dimension and $P_0\cap Z_E=L\cap Z_E$.

Given any bound $\dim W\ge4F$, write
$$
 q_* = p+2+u-4F,\qquad
 2\le\dim(P|_{K^c})=2+\dim(L|_{K^c})\le q_*.
$$
The calculation always uses the actual K. For numerical slot counts, omitting the full band of 64 columns relaxes the exterior constraints.

## Starting at three interiors

Let m be the maximum cardinality of a live interior set onto which both intersections project fully. Each interior has eight addresses. As in [the simultaneous projection argument](../projections/groups.md), every set independent on one sign modulo L projects fully on both by the sibling test. In particular $m\ge2$ and $\dim W\ge8m+4c$. Thus $p\ge8m+4c-u$.

Suppose $m=2$. No interior can be a coloop on the chosen sign modulo L. It would remain a coloop after exposing K, giving a [line](../interiors/quotients.md) moving at most one interior and two endpoints. Every interior i active on both signs modulo L can therefore be omitted from a basis of two on the chosen sign. Adding it gives a set whose projection fails on some sign by maximality. For these three interiors the [unique dependence argument](../deficient/two_short.md#the-unique-interior-dependence) applies. The dependence includes i. A singleton cannot include this active row, and for a triple the sibling and the other two rows separately would give a three-group test at i. The remaining alternative is a local monomial pair on both signs involving i, giving at most [15 independent slots](../projections/strips.md) there on either T0 sign. Each other interior is either handled the same way or has cap p on a sign where inactive. As $p\ge16$, cap p works for every interior.

In mode one take both endpoints first in a T0 basis on the sign of rank p. The remaining labels have all eleven slots among the interiors. Thus $11(p-5)\le7p$, impossible. In modes zero and two choose a basis on the chosen sign of two interiors, at least one from rows 2 through 6. This is possible since at least three interiors move by absence of coloops. Take their T0 labels first. On labels avoiding them, each endpoint has cap $J=p+2$ in mode zero, from $P_0$, or $J=p+3$ in mode two, from $P_0+Z_E$ and the seven endpoint dimensions already in L. There is at most one crossing between the basis and the endpoints, losing at most ten endpoint slots. The [outer cuts](rankone.md#counting-independent-t0-labels) lose at most 17 more. Hence
$$
             11p\le7p+2J+27.
$$
This contradicts $p\ge16$ in mode zero and $p\ge23$ in mode two. We may start at $F=6+c$.

## Classes and circuits

On the chosen post-target sign partition the moving rows into projective classes. Other live rows are stationary, and absent rows are also counted as stationary in the first pass. Define the mass of a row set to be twice its number of interiors plus its number of endpoints. Use these necessary tests.

* At least two classes meet the interiors. Killing any one class by a line moves all the others, so their combined mass is at least six by [the line test](../interiors/quotients.md).
* With at most six classes there is no singleton by the [five-group test](../interiors/starting.md#singletons-and-isolated-classes), grouping the other classes separately. Seven or more classes are allowed even with singletons.
* With three classes, a two-row class cannot contain an endpoint by the [two-group endpoint test](../interiors/starting.md#a-two-row-class-containing-an-endpoint). Each of the two other classes separately leaves the selected class free on this sign.

A pair within a class or a triple from distinct classes is a circuit. It has a dependence with all coefficients nonzero modulo the exterior L. We apply the [homogeneous sweep](localwalk.md#the-homogeneous-test) with $l$ circuit members, using the following column sets and dimensions D. Each uses budget $D+l-1$ and at most $l-1$ initial free ranks. Take the smaller rank bound.

* Outside the full band use $D=q_*-2$. The dependence on the actual exterior remains true on these columns with the same nonzero coefficients.
* If $u=0$ or there are only interiors in the circuit, use all 256 columns and $D=p$. In either case the dependence already holds modulo L before K. Otherwise delete just E, the first and last four addresses of the band, and use $D=p+1-4c$. Indeed the dependence belongs to $P\cap(L+Z_K)$, contained in $L+Z_E$ by the two identities above. The restriction of L off E has dimension at most $p+1-4c$.

Take prefix R empty, a circuit as above, or two pairs from distinct classes. Bound the T0 rank $B(R)$ of the labels meeting R by zero, the circuit bound, or the sum of the pair bounds, respectively. In mode one allow each of these prefixes also with both endpoints adjoined at additional cost five. All such bounds may be tested on the sign attaining p.

## Extensions after held rows

For any set H of held rows, start a T0 basis on the sign attaining p with all labels touching H, completing in index order. The remaining labels avoid H entirely. Write $N(H)$ for an upper bound on their count. Give a remaining live row j an integer t as follows.

| Condition | t | Representatives in H |
|---|---:|---|
| Stationary | 0 | None |
| Same class as a held row | 1 | One from that class |
| Neither above and at least two classes held | 2 | Two in distinct classes |
| Otherwise | Unrestricted | None |

Prefer an all-interior choice when possible. The representative rows are known after holding just the labels meeting H. As in the circuit argument the remaining row is in the span of L and the representatives on the exterior. The same holds on all columns unless $u=1$ and j or a representative is an endpoint, in which case include $Z_E$ on all columns. Consequently use
$$
    \text{exterior cap}=q_*-2+t,\qquad
    \text{whole cap}=p+t+
       \begin{cases}9-4c&\text{when including } Z_E,\\0&\text{otherwise.}\end{cases}
$$
Here $9-4c=8-(4c-1)$. These are [known-space tests](rankone.md#counting-independent-t0-labels) on the fresh independent slots. The known subspace may be on either sign relative to the chosen T0 basis. Whether the post-target profile actually holds is discarded before testing deficient projections. An unrestricted row allows 256 slots in each cap.

For block b, row $i=0,\ldots,8$ begins at $256(8b-124+i)$ and T0 label k at $16768+11k$. Use every potentially available label in these nine rows. Branch on selecting each cut. Both fragments of a crossing consume their slot costs, and the label counts just once. A held or absent row forbids either cut there and contributes no further labels. At each row, after charging the cuts, take as many uncut labels as possible in increasing order of their exterior costs. Each uses eleven slots, so this maximizes the count. A two-state transfer records whether the crossing to the next row was selected. Outer cuts are single local choices. This gives $N(H)$.

## Forcing a larger projection

First require $p\le B(R)+N(R)$ for every prefix, allowing all nine rows. For each profile passing this filter, branch over every subset of the stationary rows as absent, keeping both endpoints live in positive modes. Test the same inequalities again with this live mask.

The tested family consists of all live rows in mode zero and just the live interiors otherwise. For each nonempty subset S of that family, [the local walk](localwalk.md) computes an upper bound $A(S)$ on the T0 rank of its labels if a missing equation has **exact row support S** in the chosen projection. In that case every prefix must satisfy
$$
                p\le A(S)+B(R)+N(S\cup R).
$$
Indeed take the labels meeting $S\cup R$ first and bound their rank by subadditivity, including when S and R overlap. If any inequality fails, discard S as a possible support. All proper subsets are tested independently. A projection onto T is onto if every nonempty subset of T has been discarded. Otherwise a nonzero annihilator would have some such support.

For each such T add its mass to c, obtaining a lower bound on $\lfloor\dim W/4\rfloor$. When c is positive T consists of interiors, so the endpoint contribution lies in the kernel of the projection. If this improves F, decrease $q_*$ accordingly and repeat. Reject whenever $q_*<2$, a basic prefix inequality fails, or $F>16$. There are at most 64 target addresses.

## Replay

Run [check_retained.sh](check_retained.sh). The [forward calculation](retained.cpp) tests 8,552 class patterns for each mode, each of six block starts, each of four low bands and every $4(6+c)-u\le p\le211$. The [independent calculation](retained_control.cpp) labels classes by first occurrence, reconstructs the grids one slot at a time, and runs the strip and row transfers backwards. It maximizes gains at each integer budget and tests every possible level $\lfloor\dim W/4\rfloor$ separately until a prefix fails. Further levels then fail by monotonicity. In the forward calculation the strip transfer instead minimizes cost at each number of gains. The largest local rank bounds by support size one through nine are $1,6,14,26,42,62,86,99,112$.

| Mode | Initial profiles | First filter | Expanded live masks | Masks needing a second forward round | Levels tested independently | Surviving masks |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 38,586,624 | 31,293 | 130,980 | 2,872 | 95,958 | 0 |
| 1 | 37,970,880 | 1,418 | 2,547 | 0 | 2,035 | 0 |
| 2 | 37,149,888 | 22,361 | 50,769 | 2,304 | 51,222 | 0 |

The level count excludes levels already failing a basic prefix inequality. See [forward output](retained.log) and [independent output](retained_control.log).

## Prices

All tests use the fixed honest proposal before selection. For the new smaller-observation test allow 36 positions, four choices of projected sign and family, 512 supports, two choices of free sign, nine rows, eight pivot entries and two sibling orientations. The live mask is fixed. For each support use one deterministic equation of that exact support, if any, for the indicated candidate projection. The equation is necessary on the mode of interest. Discard later conditions before testing it as in [localwalk.md](localwalk.md#smaller-observation).

For a doubly varying interior use the [three-group scalar bound](../deficient/interior_projection.md#one-missing-pivot) with one empty group. Its powers 16 and 32 cost below $2^{-100}$ and $2^{-200}$ for one or both active small factors. A [uniform endpoint half](../deficient/halves.md) has a stronger bound. For a singly varying interior the [sibling monomial estimate](../deficient/monomial_graph.md#return-to-the-original-tape) costs below $2^{-98}$ and $2^{-196}$ for a specified pivot and orientation. The sign and orientation fix the scalar slope. This uses the earlier local surjectivity and [single-slot offset](../deficient/two_short.md#the-boundary-case-of-the-sibling-argument) exceptions. With ten physical rows, the [restricted Fourier mass](../deficient/factor.md) below 48 and the full mass below $2^{94}$, the additional price is less than
$$
 \frac{251}{250}\,10\,(36\cdot4\cdot512\cdot2\cdot9\cdot8\cdot2)
       (48\cdot2^{-98}+2^{94}\cdot2^{-196}) < 2^{-64}.
$$

For the slot tests allow 36 positions, 512 masks, four sign pairs, 512 held sets, nine rows, 512 representative sets and eight space types. Use deterministic index order. This includes choosing the two initial representatives in the $m=2$ count. The sweeps need 36 positions, 512 masks, four sign pairs, 512 row subsets, four column and space types, 256 strips and four tests per strip. For each rank gain, either the known affine image is onto or one fixed deficient equation suffices. Each test costs below $2^{-137}$ by [one-sign projection](../deficient/one_sign.md) and the short entries of [the local walk](localwalk.md#consecutive-gains). The total after selection is below $2^{-96}$. Neither enumeration of rank levels nor grouping of rows into hypothetical classes adds any new test spaces. [The price checker](check_retained_prices.py) verifies the arithmetic. Earlier line, endpoint, sibling, strip, class and unique-dependence comparisons retain their original prices.
