# Rank on the columns used by a correction

## Common hypotheses

Fix an admitted root and an ordinary query before the shared uniform setup and fresh proposals. Use [the direct fp32 experiment](../overlap/argument.md#statement-and-scope), with $q=2^{32}-99$, $M$ the $1024\times2560$ matrix of radix-128 digit polynomials in $R=\mathbb F_q[X]/(X^{2048}+1)$, and $T_0=MU$. All intervals exclude the right endpoint. Impose the following hypotheses.

* Use [activity, tail span and combined deficit](../partialrank/rows.md#inputs-and-events). Every row is active, some column 43 through 169 is active, and the columns from 1,408 on span in each CRT field. The sum of the two row rank deficits is at most 42.
* Use only the **slot conditions** in the second bullet of the [earlier sufficient test](../zerorows/ranks.md#a-broader-sufficient-test). They constrain the early response matrix $E$ on two windows $D=[16,64)\cup[80,128)$ and on certain targets. In particular, 384 specified columns are signed singleton monomials in distinct rows. We replace the earlier requirement that the interior images be independent of the exterior.
* Use [the low digit test](words.md#choosing-independent-words) for each of the 32 layouts. Use one of the correction tests below in each of the four regions. Different regions may use different tests.

All these checks are on fixed data. They do not run in the protocol. Scalar repair means that the tail identities hold coefficient by coefficient using field scalars. CRT repair permits polynomial multipliers and charges the ordinary product that can change.

## Four tests that use the global deficit

Work with a prospective passing L0 response. The early windows give the [same independent masks and opening comparison](../zerorows/ranks.md#what-is-needed-from-the-early-rows) at exception cost below $2^{-121}$. Put $T_1=S_1 U_{[0,256)}$. The 43 pure late rows of $S_1$ have indices $66\le x\le108$. At column $j$ they read image $i$ at offset $u$, where
$$
256x+j-16768=11i+u,\qquad 0\le u<11 .
$$

Use the [short-slot density estimate](../partialrank/rows.md#local-density-and-digit-count). Given an earlier space of dimension at most $p$ independent of $T_0$, the cost of failing to gain at least $s-\ell+1$ dimensions in either CRT field is at most
$$
4N\binom{s}{\ell}\,2^{32768\Delta-256\ell(b-24(p+s-\ell))}.
$$
Here $\Delta$ is the sum of the two rank deficits on the images read, $N$ is the number of tests, and $b$ counts at least two bits for each top layer and three for each other layer in the least favorable row, per 256 words. The [calculation](bounds.py) checks disjoint image sets between rows within each test.

| Use | $s$ | $p$ | $\ell$ | Minimum $b$ | Bits left after charging 42 |
|---|---:|---:|---:|---:|---:|
| Mixed characters | up to 6 | 0 | 1 | 5,585 | 22,757 |
| Selected images and their mates | 10 | 8 | 1 | 5,957 | 44,280 |
| Raw inputs to B1 | 43 | 60 | 2 | 5,213 | 51,700 |
| Addresses B1 never reads | 43 | 0 | 32 | 744 | 2,555,869 |

The second line includes six early rows and up to two unselected mates. For B1 use the [last three bands at indices 11 through 26](../zerorows/ranks.md#late-products-and-compression). The raw count permits a missing row per sign, possibly at different indices. The last line supplies twelve directions on addresses 224 through 255. The [three dual counts](../partialrank/products.md#three-or-four-b1-reductions) then have margins of at least 36,874 bits for scalar repair and 53,300 for CRT repair. The earlier [B0 and first 296 comparisons](../partialrank/products.md#the-first-296-comparisons) already allow deficit 42.

## Four correction regions

For $0\le a<4$ let $P_a=64a+[27,47)$ and $J_a=[16,256)\setminus(64a+[14,53))$. Changes on $P_a$ can be balanced on $J_a$ for all early rows by the [window argument](../zerorows/ranks.md#what-is-needed-from-the-early-rows). Indeed the early rank on $J_a\cup P_a$ equals that on $J_a$. For late rows seek a gain of 43 or 42 modulo the early rows on $J_a$. For either gain a right inverse simultaneously restores the independent late rows and all early rows. Combine the two field solutions by CRT. Each sign can omit at most one late row, for at most 2,048 additional scalar observations across both signs.

Let $I_a$ contain every image read by the pure late rows on $J_a$. The sets of indices within a region are disjoint between late rows. Write $\Delta_a$ for the combined row deficit of $M[I_a,:]$. The following tests give sufficient conditions.

**Small local deficit.** Insert $s=43,p=60,b\ge4677$ in the density bound. A deficit $\Delta_a\le17$ gives gain 43 using $\ell=1$. A deficit at most 35 gives gain 42 using $\ell=2$. The smallest margin before the sign and subset count is $2\cdot256(4677-24\cdot101)-35\cdot32768=6656$ bits. Only the marginal on $I_a$ enters this calculation.

**At most 25 exceptional indices.** In each field suppose that the other rows of $M[I_a,:]$ are independent modulo the same set of at most 25 exceptional rows. The ordinary images are thus jointly uniform and independent of the exceptions by the fiber count. Order late rows by decreasing number of exceptional indices read, resolving ties by index. This order depends only on $M$ and the layout.

At the first row use any odd column of $D\cap J_a$. Every early row vanishes there since nonzero mask slots have even addresses. The image read in this slot is marginally uniform even if exceptional. This follows from activity and invertibility of a short nonzero entry in both fields. A specified zero projection fixes the entire short slot. Its eight layers cost at least $23\cdot256$ bits on the grid. Take this estimate before exposing the exceptional images.

For every later row of zero-based order $t$, expose all exceptional images and the preceding rows' images. The number $n$ of lost images satisfies $(t+1)n\le25$. Each lost image removes at most $8\cdot32=256$ bits per 256 words. The earlier span now has dimension at most $60+t$. Among the still uniform slots, membership in that span costs at least
$$
256(4677-256n-24(60+t))\ \ge\ 256\cdot141
$$
bits before the grid density. To see this, at most $60+t$ pivot slots determine the entire projected row, and uniform images in that row fix the stated bits for any prescribed row. Upper-bound failure against the span of all preceding rows without conditioning on earlier successes. Summing gives gain 43. With 26 exceptional indices the estimate at $t=1,n=13$ fails.

**Repeated rows.** Partition $I_a$ into classes of identical input rows with at most 21 copies beyond the first in each class, summed over classes. Require the distinct representatives to be independent in both fields. Count the indices in classes of size at least two. There are at most 42. Order late rows by decreasing number of these indices read. At step $t$ expose the previous classes and keep one occurrence of each fresh class in the current row. Let $n_t$ count the remaining occurrences. They may depend on the retained ones. We only need the retained slots when upper-bounding the probability of a prescribed full row.

Across the region $\sum_t n_t\le21$, so at most one row has $n_t>10$. Skip its rank requirement and still expose its images at its turn. All other rows satisfy $(t+1)n_t\le42$ by the ordering. Substituting $n=n_t$ in the preceding bound gives at least $256\cdot605$ bits. This proves gain 42 for every placement, including pairs that make one row identical to another on the whole correction region. See [sortedLoss and exceptionalLoss](FreeRows.lean) and the [integer margins](bounds.log). The total cost of the four regional tests, including both signs and grid density, is below $2^{-5000}$.

## Why a missing row matters

For $a=0$, rows 66 and 77 are eleven rows apart. Their image indices differ by 256 at every column and their offsets within each image agree. Pair the 19 indices touched by row 66 on $J_0=[53,256)$ with their translates by 256. Use identical input rows within each pair. The two late rows then agree on $J_0$ for **every** setup. The images on $P_0$ are disjoint from these pairs. The [reconstruction](history.log) finds a difference at all 20 target slots. Thus this example invalidates the full-rank correction test. It says nothing by itself about honest rejection.

Rows 60 through 65 and 109 remain unpaid. A gain of 43 in all regions leaves seven unpaid rows. A gain of 42 leaves up to eight. For scalar repair the [half comparison](../partialrank/products.md#four-final-outputs) allows eight. CRT repair with eight requires [smaller projections](windows.md).
