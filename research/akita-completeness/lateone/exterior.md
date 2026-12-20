# Exterior labels and the rank of the whole product matrix

Keep the [fixed honest input and shared ideal tape](../reverse/README.md#tests-before-observing-the-target) at the original proposal before selection. The proof size and protocol are unchanged. For one large sign write L for its T0 observation space, $P_0$ for L plus the interiors, P for L plus all products and $W=P\cap Z_K$. K consists of the live multiplier addresses. Let $r\in\{1,2\}$ denote the product rank on that sign after K, with the [line tests](../interiors/quotients.md) already applied. In particular no nonzero line moves only one or two products. Such a line would have a comparison on this sign alone.

Let V be the full 64-address low band containing K. Let $p=\max_\sigma\dim L_\sigma$ and
$$
     Q=\dim(P|_{V^c}),\qquad \alpha=p-Q.
$$
In the low bands, call a whole T0 label exterior if any of its physical slots in the nine product rows lies outside the full band of 64 columns. The rank of the exterior labels on either T0 sign is at most
$$
                             Q+r-1.                    \tag{1}
$$
This uses the post-target rank r on the actual complement of K. Q and the numerical gap use the relaxed complement of V, so every coordinate in a remaining label lies in V. A dependence modulo the restriction of L off K persists off V. No post-target rank is inferred after this further restriction.

## Charging an interval of columns

Restrict a matrix of generators of P to the exterior columns, in a fixed order. A pivot below is a column increasing its column rank. The number of pivots is at most Q. On a contiguous segment we read columns in one direction. Each row uses labels of width eleven, clipped to the segment. Extend the grid through fixed data with observation vectors zero. Order the labels by the **unclipped** starts t in that direction. Thus labels already covering the first column enter in order from oldest to newest. The nine row starts have distinct residues modulo eleven. When the same physical label occurs twice it can increase the observed rank only once.

Choose one T0 sign to measure the label rank. Hold the opposite T0 components. For each label whose vector increases the rank of those held, consider its row i. Look forward from its start through this same label. At a column x during this label, call another row older if its current label started before t. As x increases, these older rows can only be lost. Let $d_i$ be the number of initial columns during which row i lies in their span in the post-target row configuration. Use the periodic eleven-column grid, before clipping the interval to the segment. The rank configuration is the one modulo the restriction of L outside K. In particular $d_i=11$ on a stationary row.

**Every column of the clipped interval $[t,t+d_i)$ is a pivot.** To prove this, take the older rows remaining at the end of the interval, or just before clipping on the right if shorter. They suffice to express i on the exterior modulo L. Throughout the interval their values are already held. This remains true when other rows outside this subset change labels partway through.

Use the [homogeneous argument](localwalk.md#the-homogeneous-test) on i and these older rows with offsets in the exterior restriction of L. Before reading the incoming label, impose all previously read exterior columns, including earlier segments if any, in the homogeneous system of relations. Their row values are known, since the incoming label has not appeared there. Set the coefficient of i to one. A true relation is in this affine chart. The possible incoming slots must belong to the affine image obtained from the other rows and the offset. If this image is deficient, one specified equation on distinct slots of the fresh label costs less than $2^{-137}$ by [one-sign projection](../deficient/one_sign.md). The choice of the older subset is priced explicitly. Its rank condition and the existence of the relation are dropped before applying the probability estimate.

If the image is onto, the direction of the chart maps onto the interval. Equivalently, combinations of the older rows and L vanishing on the earlier columns can give arbitrary values on the interval. Hence even in the full matrix all these columns increase rank over the earlier ones. For a label starting before the segment, the interval begins at its first column. This proof works in either direction and requires no claim about the distribution of an unknown multiplier. Overlapping intervals charge their union once.

## Distinct ends and the first segment

At any column, greedily take a basis of the post-target rows in order of their current labels from oldest to newest. A row is skipped precisely during its initial interval of length $d_i$. Thus exactly $9-r$ of the nine intervals cover each column on the unbounded periodic grid. All lengths are at least two. At the start of i and one column later at most one other row could be missing from the older rows. Deleting two rows cannot lower rank by the line condition. Since the coverage is constant, the number of intervals ending at any cut is the number starting there. Therefore **all starts and all ends are distinct**. These assertions also hold for stationary rows, whose intervals end when their next label starts.

Choose an exterior segment of length at least 64. Inside it choose 57 consecutive columns starting at x with no cut at $x+1$. The residues of the nine cuts are a translate of $\{3i\bmod11:0\le i\le8\}$ or its reflection, with longest run seven. There are eight choices of start in 64 columns. The last column $x+56$ is also a noncut. Sweep just these 57 columns first.

At most r gaining labels have empty clipped interval. Their labels already cover the first column and they were taken in its greedy basis of rows. For all other gains, each nonempty connected component of the union of clipped intervals has at least one more column than the number of intervals making it up.

* If neither boundary clips it, use distinct starts. Lengths at least two leave the last column unused as a start.
* If only the left boundary clips it, use distinct exclusive ends. The first possible end $x+1$ is missing.
* If only the right boundary clips it, use distinct starts. The last column is a noncut.
* For the full length, any interval meeting it starts in a range of 67 columns. Six complete periods and one extra column give at most 55 starts.

Consequently the label rank here exceeds the matrix rank by at most $r-1$. If there are no paid intervals but an initial label gains, its slot in the segment is nonzero outside the same one-sign price, so the matrix rank is at least one. With no gains the bound holds directly.

Extend the segment to either side one column at a time, keeping the columns already used first in the matrix order. At most one new label enters. If it gains rank, its row is dependent on the other eight modulo the exterior of L. Use the single-column argument with those rows held. The rank excess cannot increase.

## A second segment

At an interior band the two exterior segments meet the two outer ends of the physical rows. Start the second segment at its outer end after the first segment has been read in full. At the initial column all labels crossing into neighboring rows are already held, since their other fragments occur at the opposite end. There may be an unshared outer partial label. A distinct label can also begin exactly at an internal row boundary, with start zero in the new orientation. There is at most one such exact boundary since residues are distinct.

Use a prefix of length 57 through 64 ending at a noncut. Only the outer partial can gain with an empty interval. If it does, all other gaining labels start at nonnegative positions. A nonempty union of their intervals has at least one slack column by distinct starts, lengths at least two and the missing final start. If there is just the free gain, its slot at the initial column must still be a pivot. The other seven or more rows already held suffice to express it since deleting two rows preserves rank. The argument uses the earlier segment first in the matrix order. With no free gain the distinct starts alone suffice.

Extending to the rest of this segment adds no excess. This proves (1), including a band at the outer edge where there is only the first segment.

## Replay and charges

[The interval control](hall_control.cpp) enumerates the rank-one and rank-two patterns on nine rows for which every nonzero direction moves at least three products. It constructs the periodic bases in both directions. For each of the [distinct grids](hall_control.log) it checks the lengths and distinct ends and maximizes the excess of gains over pivots on the two starting segments. A state keeps the last end covered. In the second segment only the outer label can be new with negative start. In either segment a nonempty family with no charged intervals still spends one pivot.

In each of the $6\cdot4$ block and band choices allow four sign pairs, 512 masks, 512 subsets of earlier rows, four sweep stages, two directions, 512 steps, eleven lengths and eight types of equation. The two extensions account for two of the stages. The grid fixes the start of each segment. Including the $251/250$ selection factor, at $2^{-137}$ per test the total is less than $2^{-92}$. [The joint replay](check_dense.sh) checks the counts and the [interior conclusion](dense.md).
