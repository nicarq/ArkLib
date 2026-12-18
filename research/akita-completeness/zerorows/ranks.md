# Repairing the shared setup when early products vanish

## Inputs

Use the [direct 30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94) and the [same ideal experiment](../overlap/argument.md#statement-and-scope). Fix the admitted table of coefficients and the ordinary query before the setup and fresh proposal draws. Work on one prospective proposal at each earlier search. Keep the L0 response pass wherever its balanced representation is needed. No conditioning on reaching a later level is used.

Let $M$ be the 1,024 by 2,560 matrix of balanced radix-128 digit polynomials over $R=\mathbb F_q[X]/(X^{2048}+1)$, $q=2^{32}-99$. Let $U$ be the single uniform setup tape. Write $T_0=MU$, $T_1=S_1 U_{[0,256)}$. The first 60 rows $E$ of $S_1$ contain the six radix-eight digits of each L0 response in order. Slot $6c+t$ in this stream is at row and column $(x,j)$ when $6c+t=256x+j$. All intervals exclude their upper endpoint. See the [digit order](../maskrank/counting.md#experiment-and-sets-of-coordinates) and [shared setup layout](../partialrank/rows.md#inputs-and-events).

Define two sets of columns $D_0=[16,64)$, $D_1=[80,128)$ and $D=D_0\cup D_1$. The four sets of tape entries that we must be able to vary are $P_a=64a+[27,47)$ for $0\le a<4$. Write $P$ for their union.

## A family of fixed tables

Choose $0\le k\le21$. The late rows use T0 indices 11 through 1,012. Among the 22 remaining indices take the last $\min(11,k+1)$ rows and, if necessary, the first $k-10$ rows to obtain a set $B$ of size $k+1$. More generally any $k+1$ indices outside that interval work. The [generator](geometry.py) uses the following rules.

1. From columns 1,410 through 2,431 remove the first $k$ whose six slots miss $D$. Put a single one in each remaining column and in column 2,432, assigning successive rows **outside** $B$. Assign all rows in $B$ to column 2,433 with a one in each. These are constant polynomials. The removed columns are zero.
2. In column 45 put a single one at the first row outside $B$. This contributes only slot 270 at $(1,14)$ because each mask coefficient lies in $[-2,2]$.
3. In columns before 1,408 or after 2,433 whose six slots all avoid $D\cup P$, allow any digit polynomials subject to admission and equality of the rows in $B$. This gives 550 columns before and 48 after. All unspecified entries are zero.

These are restrictions on the input to the existing prover. No randomization or additional checks are required. At $k=0$ with the optional entries zero this is exactly the [full-rank table missed by the old test](../maskrank/README.md#a-full-rank-input-missed-by-the-test).

Every row is active and column 45 is active. The tail $[1408,2560)$ contains a coordinate basis on the $1023-k$ rows outside $B$ and the indicator of $B$. In both CRT factors the rank is $1024-k$, the tail spans all columns, and the combined deficit is $2k\le42$. The $1023-k$ raw images outside $B$ are jointly uniform and independent of the remaining images, which are identical to one another. To see this, hold all setup entries outside the assigned columns fixed and vary those assigned entries. Every raw image used as an independent input in [the low digit calculation](mixing.md) has index between 11 and 1,012.

## A broader sufficient test

The construction above supplies examples. A fixed admitted table can also use the bound directly by meeting the following conditions. This version allows dependencies among the 22 exterior rows beyond equality.

* Keep the [activity and tail span conditions](../partialrank/rows.md#inputs-and-events). In each CRT factor require the full row rank minus the rank of rows 0 through 10 and 1,013 through 1,023 to equal 1,002. These exterior rows have rank at least one in each factor by activity and shortness. Hence the full rank in each factor is at least 1,003. The gain condition means that the 1,002 interior outputs are jointly uniform given all exterior outputs, by the fiber count of the linear map. This gives exactly the freedom used below.
* Test the six-slot groups of $E$ on $D$ in rows 33 through 56 and on $D\cup P$ in all other rows of $E$. At a slot $6c$ falling in the first set require column $c$ to be a single signed monomial, in a distinct input row for each of the 384 such columns. At a slot $6c$ in the other set require column $c$ to vanish. If only higher slots of the group are tested, either a zero column or any one signed monomial suffices. Finally require a single signed monomial at column 2,432. It may use a row already used elsewhere.

Here a single signed monomial means that one row entry is $\pm X^v$ and every other entry of that column is zero. Multiplication by this unit rotates and signs the mask. Its 128-bit law stays injective under projection, and all five upper digits are zero. The [enumeration](coverage.log) finds 816 columns forced to zero, 152 where only upper digits are tested and 385 specified singletons including column 2,432. That leaves **1,207 columns** with no constraint from this slot test. They still affect rank, tail span, activity and admission. The 598 optional columns in the explicit family are a subset for which the rank argument is automatic with the specified equalities.

## What is needed from the early rows

For $0\le a<4$ set $J_a=[16,256)\setminus[64a+14,64a+53)$. The earlier proof compared the rank on $J_a$ to that on **all** 256 columns. For this calculation compare it only to the rank on $J_a\cup P_a$. A change supported on $P_a$ can be corrected on $J_a$ whenever those two column spaces agree. Every other address stays fixed at this step.

On $D$ the only active early rows are 33 through 56. In each such row the entries on $D$ are zero except when $256x+j$ is divisible by six. Then the entry is one entire mask. Each of the two sets $D_b$ has eight such columns for each row residue modulo three. The three column sets are disjoint. For each residue the eight corresponding rows give an eight by eight matrix of distinct independently sampled masks. The two windows together give eight by sixteen. Every mask position used here belongs to a separate singleton assignment. The [position check](geometry.log) includes all 22 values of $k$.

Each projected mask has $2^{128}$ equally likely values by the [stream rule](../refs/stream.rs#L10) and [short-slot injectivity](../maskrank/counting.md#the-static-hypotheses). Fix a factor and expose the rows in order. In a square, each preceding span is determined by at most seven pivot entries per new row, so membership costs at least 128 bits. On the doubled window also allow the fixed projection of row 60 on that residue. This opening row depends on the fixed input and the [ordinary opening coordinates](../moving/points.hpp#L77). It can be fixed independently of the L0 masks. With at most eight pivots in sixteen positions, membership costs at least $8\cdot128$ bits. The overall exception is at most
$$
 2\cdot2\cdot3\cdot8\,2^{-128}+2\cdot3\cdot8\,2^{-1024}<2^{-121}.
$$
The second comparison guarantees independence modulo the opening row even when its restriction is zero. Both calculations precede selection.

On success the following statements hold in each factor.

* The 24 rows are independent on each $D_b$ and the 16 rows 38 through 53 are independent on $[32,256)$, which contains $D_1$.
* For $a=0$ use $D_1\subseteq J_a$. For the other three values use $D_0\subseteq J_a$. A relation on $J_a$ must have zero coefficients on rows 33 through 56 by restriction to that window. Every remaining early row vanishes on $P_a$. Thus the relation still holds on $J_a\cup P_a$. In particular the lost rank relevant to the repair is zero. Row 57 can have nonzero values in columns 0 through 11, which the repair leaves untouched.
* The six early products used at each [middle position](mixing.md#selecting-the-image-cells) are independent modulo the indicated unselected halves of image pairs. For rows 34 through 56 use the doubled window modulo row 60. Other unselected halves vanish there. The only layout using row 57 has no unselected halves. Its nonzero entry at position zero, from column 2,432, gives the sixth pivot after the other five rows were separated on $D$.

## Late products and compression

Use the [local density and digit count](../partialrank/rows.md#local-density-and-digit-count) with **local deficit zero**. The T0 indices read by rows 66 through 108 range from $\lfloor(256\cdot66-16768)/11\rfloor=11$ to $\lfloor(256\cdot108+255-16768)/11\rfloor=1012$. See [anchorSlot](ZeroRows.lean). These 1,002 coordinates are jointly uniform by the position of $B$. The test uses their marginal before any of the other measurements. Charging the global deficit at this point would give a vacuous estimate at $k=21$. For a test in one factor selecting $s$ late rows, allowing an earlier subspace of dimension $p$, and failing to gain at least $s-\ell+1$ dimensions, the cost over both signs and $N$ possible tests is bounded by
$$
 4N\binom{s}{\ell}2^{-256\ell(b-24(p+s-\ell))}.
$$
Here $b$ counts the available bits per 256 words in the least favorable row. The [integer checks](bounds.log) use disjoint images in each test. For the two layouts that share a block with unselected halves, include those halves in the earlier space.

| Use | Columns | $s$ | $p$ | $\ell$ | Minimum $b$ |
|---|---|---:|---:|---:|---:|
| Mixed low characters | 16 through 255 | up to 6 | 0 | 1 | 5,585 |
| Middle and high | all | 10 | 8 | 1 | 5,957 |
| Raw B1 products | 32 through 255 | 43 | 60 | 1 | 5,213 |
| Addresses B1 misses | 224 through 255 | 43 | 0 | 32 | 744 |
| Correcting the final four outputs | each $J_a$ | 43 | 60 | 1 | 4,677 |

All 43 pure late rows, 66 through 108, are therefore independent modulo the early span on each $J_a$, except on the indicated events. The shared coordinates only enter the later measurements. A relation involving both sets of rows on $J_a$ first loses all late coefficients, then extends to $P_a$ by the preceding argument. See [ranksAfterRepair](ZeroRows.lean) applied to the restriction from $J_a\cup P_a$ to $J_a$ with zeros elsewhere. A linear right inverse on the image supplies a correction, separately in each factor.

Keep the [B0 repairs and six later outputs](../partialrank/products.md#the-ordinary-observations) with their original exceptions. Their hypotheses allow deficit 42. Apply the [joint B1 count](../partialrank/products.md#three-or-four-b1-reductions) to the **last three** bands at indices 11 through 26. The rows used are 38 through 53, 66 through 81 and 93 through 108. The raw count can afford one missing dimension per factor. Charge $e=2558$ scalars for D0 and the high coefficients of A0. Since B1 never reads the final 32 addresses, the available twelve directions there reduce the rotation-stable observation dimension to $m=98\cdot2048$. The three exponents in the dual count have margins at least 53,300 bits. Keeping all 110 rows in the observation bound would fail this check.

Finally apply the [separate half comparison](../partialrank/products.md#four-final-outputs). Only rows 60 through 65 and 109 need to be charged, so $u=7$. With $P_*=7415$ the combined failure bound is
$$
 8q^{64}2^{7415+7\cdot2048}/q^{768}<2^{-773}.
$$
An eighth unpaid row exceeds this estimate. The two halves need no independence. Use the original [convex averaging and prices](../partialrank/README.md#pricing-two-halves). Adding all the new exceptions including [the L1 mask test](mixing.md#why-a-low-cell-is-nearly-uniform), then restoring the first-passing factor 1.009, costs less than $2^{-40}$ against the existing $2^{-30}$ allowance.
