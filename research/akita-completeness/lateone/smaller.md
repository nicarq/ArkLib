# The smaller sign cannot have earlier rank one

Keep the fixed request and unselected honest law in [rankone.md](rankone.md). Let the two sign ranks after z and the target entries be $(s,1)$ with $s\in\{2,3\}$. Suppose the sign of post-target rank one already had **interior rank one** modulo L just after z. This case is excluded outside the priced comparisons and exceptions. [circuits.md](circuits.md) covers high bands. Here K is low, with the original live mask.

## Numerical choices

Call the rank-one sign the smaller sign. The opposite interior rank a is at least s. On the smaller sign put $v=\dim(P/P_0)$ for its endpoint gain. The endpoint test gives $v\le1$ and $P\subseteq P_0+Z_E$ on both signs. The interiors span each post-target sign. Thus every nonzero interior on the smaller sign remains nonzero on it after K.

Write D for the active interiors on this sign, including active endpoints as well when $v=0$. Activity here is measured before K. For $v=0$ the entire sign survives unchanged. By [the line comparison](../interiors/quotients.md) D includes at least two interiors. If there are exactly two, both endpoints must move on this sign after K. Write $D'$ for D augmented by the endpoints when $v=1$ and there are exactly two such interiors. Every member of $D'$ moves after K.

Let m be the largest size of an interior set projecting fully on both signs from $W_\sigma=P_\sigma\cap Z_K$. As in [groups.md](../projections/groups.md), $m\ge a$, and every maximum set spans both interior ranks. Write $p=\max_\sigma\dim L_\sigma$ and use three cases.

| v | c | What is required | Endpoint cap after an active interior |
|---|---|---|---|
| 0 | 0 | No extra requirement | $p+1$ |
| 1 | 1 | A local monomial relation between the endpoints on some sign | $p+6$ |
| 1 | 2 | All eight endpoint positions on each sign | $p+2$ |

For positive v apply [the endpoint increment test](../deficient/three_short.md#first-remove-any-endpoint-increment). The endpoint-only space on both signs has dimension at least $4c$. On the smaller sign before adding the endpoints it already has dimension at least $4c-1$. Thus the endpoints belong to the span of L and any active interior, enlarged by the eight endpoint positions, giving the table. In the first case we need no assumption on the opposite endpoint gain.

Use $Q$ for the exterior dimension of P on the smaller sign and $q_*$ for the allowance
$$
  1\le Q=1+\dim(L|_{K^c})\le q_*=p+1+v-8m-4c .
$$
Indeed both intersections have dimension at least $8m+4c$. For numerical exterior charges omit the full band of 64 columns, a relaxation of omitting just K. The 256 physical columns are the ones used in [the label layout](rankone.md#counting-independent-t0-labels).

Choose any $i\in D$ and read its labels first. Every other row of D has cap $p+1$ on slots of independent labels avoiding i. Every row outside D other than the endpoints at positive v is inactive on this sign before K, and has cap p on **all** its independent slots. The exterior cap on all labels of these inactive rows is $q_*-1$. On every other row the exterior cap on labels avoiding i is $q_*$. Indeed the projection of P outside K is the projection of L and i there. For $v=0$ one may start with an active endpoint as well. Each separate known-space test applies to the deterministic basis for that order and drops subsequent conditions before using the [one-sign law](../deficient/one_sign.md).

## Pair bounds

For any two members of D there is a dependence with both coefficients nonzero on all 256 columns modulo L. For any two members of $D'$ there is one outside the full band modulo the exterior L. Use [the weighted path](../twolive/projective.md) in these two situations, with budgets $p+1$ and $q_*$ respectively. Its result bounds the rank of **all** labels touching the pair on either T0 sign. The second test gives zero cost to widths erased by the full band. The one-unit transfer from a long strip to a preceding short one is used only on two intact strips, the first starting at a true interior cut.

For a pair in $D'$ also bound the rank of just those labels touching exterior columns of the pair. For a smaller circular separation d of at least two, sweep each of the one or two exterior intervals separately. Charge the same homogeneous system on both intervals. There is at most one initial rank free per interval. If the strips within these intervals have positive lengths w, put $b=\sum_w\max(0,d-w)$. The rank is at most
$$
              \#\text{intervals}+\left\lfloor(q_*+b)/d\right\rfloor
$$
by (1) of [circuits.md](circuits.md). A physical label counted in more than one position contributes once.

At $c=1$ let r be the larger of the T0 label ranks of both endpoints together. The local relation on one sign uses a space of dimension at most r. Apply (2) of [circuits.md](circuits.md) on the T0 sign attaining r. The endpoint distance is two, so $2(r-1)-2\le r+1$ and $r\le5$.

## Two projected interiors

Here $a=s=2$. There is no interior coloop on that sign, since a coloop would persist after K and a line moving only it and at most two endpoints has a comparison. An interior active on both signs can therefore be omitted from a size-two basis on the rank-two sign. Adding it gives a set whose joint projection fails. The [unique circuit test](../deficient/two_short.md#the-unique-interior-dependence) requires a local monomial pair on both signs. Its two whole rows have cap 15 by [the strip bound](../projections/strips.md). All other interiors have cap p on a sign where inactive. Since $p\ge16$, every interior has cap p.

At $c=1$ hold the endpoint labels first. At most five ranks are held, and all other labels have eleven slots among the interiors. Thus $11(p-5)\le7p$, impossible. In the other two cases start with an active interior. At most one endpoint can share a crossing with this anchor, losing at most ten slots from its endpoint cap J. Since the outer cuts lose at most 17 slots, $11p\le7p+2J+27$. For $c=0$ this contradicts $p\ge16$, and for $c=2$ it contradicts $p\ge23$.

## Three or more projected interiors

Read one active interior i first. It meets at most 25 labels. The six other interiors have conditional cap $p+1$ and both endpoints have cap at most $p+6$. Thus
$$
     11(p-25)\le 6(p+1)+2(p+6)+17
$$
and $p\le103$. For testing $m\ge3$ initially take $m=3$ in $q_*$, giving the range $24+4c-v\le p\le103$. The enumeration in [smaller.cpp](smaller.cpp) uses the six block starts $256(8b-124)$ for $23\le b\le28$, the four possible low bands, the three numerical cases and every allowed D.

First, if a pair with a bound R on its entire label rank meets D, read it first starting at the member in D. Then $11(p-R)$ is bounded by the sum of the remaining row caps plus 17. This gives the first filter.

Next, for every $i\in D$ require a T0 rank of at least p in the following relaxation. Different tests may use different T0 bases. Use the same order of T0 labels on either sign, choosing an extension basis by label index at each priority.

* Start with the labels touching i. In a test with a second priority T, take the other labels touching T next. Finish with all other labels.
* Branch on the subset of labels crossing a row or outer boundary. Charge each selected fragment to its row and exterior cap, subject to the exemptions for labels touching i. For a label in a single row with all eleven slots intact, take those of least exterior cost first. This maximizes the count for the row and minimizes any contribution to an exterior-only pair limit.
* A selected label touching a pair consumes one unit of its rank bound even when both rows touch it. In the exterior-only test count it just when it touches an exterior slot there. If a pair exceeds a limit by h, at least h uncut labels contributing to the limit must be removed. Reject if there are none. If only one row can lose such labels, decrease its allowance by h and repeat. Otherwise use the upper bound of the total less h. Of the bounds from two-row losses use only the strongest. This may overestimate the possible total.

For $m\ge4$ repeat the anchor tests with $q_*$ reduced by eight, first checking that the new allowance is positive. For $m=3$ take a projected maximum T of size three. It spans the smaller sign, so pick its first member of D as i. Bound the larger T0 rank $r_T$ by the same count restricted to labels touching T. For this partial count the same pair and row bounds apply.

Use [the simultaneous cap after T](../projections/groups.md#a-simultaneous-cap-after-a-projected-set) on the full count with T as second priority. Specifically the interior projection is known from T, since the endpoints add only endpoint addresses modulo the interiors. The missing equation at $T\cup\{j\}$ involves j. The local uniform-product test forces $B_j$ on some sign into the local L for these four rows plus the span of the three known products. Put $x=r_T+3$. If the greater additional T0 rank is h and $b_j$ is the sum of $11-w$ over boundary fragments of width w at j from labels avoiding T, then
$$
       11h-b_j\le x+h.
$$
Thus the additional slot cap at j on labels **avoiding T** is $x+\lfloor(x+b_j)/10\rfloor$. The argument uses the original K throughout. Enlarging the omitted band only relaxes the numerical bounds.

## Checks and prices

Run [check_higher.sh](check_higher.sh) with the research directory as RESEARCH if the scripts are not installed directly below it. The first three lines of each replay treat this case. The remaining lines check [two projected interiors when both ranks are one](../twolive/doubles.md). The two final columns below use the disjoint cases of a projected maximum of size three or at least four.

| v | c | Profiles tested | First filter | Every anchor | Three | At least four |
|---|---|---:|---:|---:|---:|---:|
| 0 | 0 | 800640 | 5716 | 4 | 0 | 0 |
| 1 | 1 | 221760 | 16092 | 38 | 0 | 0 |
| 1 | 2 | 210240 | 5927 | 172 | 0 | 0 |

[smaller_control.cpp](smaller_control.cpp) reconstructs labels and pair widths from physical slots and branches over all ways to meet a violated pair limit. It matches the first filter. It leaves 4, 12 and 172 choices after the anchors, removing 26 additional profiles by enforcing all pair limits together. No extension survives.

For the new known-space tests allow six blocks, four bands, 512 live masks, four sign pairs, nine choices of i, 128 choices of T, nine rows, 128 choices of local supports and 64 space types or deterministic orders. This is fewer than $2^{43}$ tests. The pair walks need at most $6\cdot4\cdot512\cdot4\cdot72\cdot2\cdot100\cdot4<2^{32}$ additional tests including orientations, full or exterior columns, steps and tests per step. The one-sign price below $2^{-137}$ gives a combined cost below $2^{-92}$ after the $251/250$ transfer. The earlier projected-half, comparison and strip prices remain separate. These conclusions use the fixed honest proposal before selection.
