# Reducing the remaining image question to 21 expectations

Use the [same ideal experiment, event $J$ and exhaustion event $H$](argument.md#statement-and-scope). Every expectation here includes the probability of reaching the stage. Nothing divides by the probability of a successful prefix.

## Statement

Compute $R$ like [the earlier score $V$](argument.md#scoring-a-history), except price **every** T2 digit cell at 4,816, including the cells below that mean. Thus $R$ uses no T2 outputs. It still depends on the pre-point opening charges, actual response digits after the carry, low-cell eligibility and the earlier random draws. The following second inequality uses the same 126 designated rows as $V$.

$$
 \Pr[J\land H]\le
 \Pr[J\land V>3\cdot10^9\land R>5\cdot10^8]
 +\sum_{b\in U}\mathbb E[1_J L_b]+61/10^6 .
$$

Here $U=\{0,\ldots,11,14,15,23,\ldots,29\}$ has 21 elements. Each $0\le L_b\le1$ inspects only the **remaining** part of that block and its designated set. These sets may depend on the local observations of the corresponding [rank proofs](../frequency/argument.md#choose-three-rows-before-seeing-the-images). The bound holds for each fixed independent input. Using only the $R$ test drops the $V$ condition on the right and leaves the same additive allowance.

The reduction makes no assumption about the 174 images' law. It leaves their actual expectations unevaluated. For a sufficient numerical target, a joint large-score mass at most 0.005 and a total remaining loss at most 0.004 imply a joint L3 exhaustion probability below 0.0091. Neither input to this implication has been proved for all honest roots.

## One test per part of a block

Partition each block of ten rows into its designated rows and its complement. Omit empty parts. The [schedule](marginals.log) has 23 parts containing the 126 covered images and 21 parts containing the remaining 174. Use one rate and budget for each part. For size $n$, let $w$ be the smaller of $n$ and the number of type-one rows among all ten possible positions in the block. An image has eight cells of a single type. The counts $n,w$ are fixed before the setup even when the selected row indices vary.

For each part $i$ take its positive image deviations $z=(X-4816)_+$, its listed twice tilt $r_i>0$, and its fee $F_i$. Define
$$
 P_i=\sum_{\text{cells in }i} z(a_t+u_t z),\qquad
 D=\sum_i 1/r_i,\qquad w_i=\frac{1}{r_iD},\qquad \theta_i=\frac{r_i}{2\cdot10^9}.
$$
Use $a=(44000,78000)$ and $u=(167,336)$ as in the first test. The subscripted $w_i$ are probability weights. Set $\ell_i=1$ if any cell in the part exceeds 7,616 energy. Otherwise use
$$
 \ell_i=\min\left(1,\left[w_i+\frac{P_i-F_i}{2\cdot10^9 D}\right]_+\right).
$$
The $L_b$ in the statement is $\ell_i$ for the remaining part of block $b$. The loss is zero at or below $F_i-1/\theta_i$ when the cell cutoff holds. Its value at the fee is $w_i$. [local_loss](marginals.py) uses exact fractions.

If the total bill exceeds the total fees then $\sum_i\ell_i\ge1$. This holds immediately if any term is capped at one. Otherwise omitting negative summands only increases the sum of the expressions inside the positive parts, whose sum is at least one. See [cappedLoss and localExcess](Prices.lean). The same conclusion holds for any cutoff failure. Taking expectations separately works even if the largest losses in every block occur on the same draws.

## Why the covered parts are cheap

On a part passing the cutoff, $\ell_i\le w_i\exp(\theta_i(P_i-F_i))$ by $1+x\le\exp x$. See [lossTilt](Prices.lean). Use the [truncated digit moments](argument.md#overlapping-image-columns) with exponent 13 and each part's listed rate. The factors use the worst possible type-one counts, so a split cannot get a better rate by looking at the energies. On the local uniform branch, the upper bound on one part's loss before transfer is
$$
 \frac{q}{q-99\cdot1280}\left(8n p_0+w_i2^{-13}\right),
 \qquad p_0=\Pr_{\rm digits}[X>7616].
$$
A zero part has zero loss. The local rank error, if any, is charged separately. Drop unrelated restrictions for these nonnegative expectations. The weights of the 23 covered parts sum to $4088/8411$. Their loss after first-passing transfer costs at most $59875205/10^{12}$. This calculation does not expose one block's outputs in the comparison for another.

For orientation, applying the same comparison **hypothetically** to the other 21 parts gives $63320259/10^{12}$ after transfer. This is a reference value for the sum. Uniformity of the remaining parts has not been established. Even a bound of 64 times that reference value for their total actual loss, combined with 0.005 joint large-score mass, would yield less than 0.0092 for L3. The [integer checks](marginals.py) verify the implication only.

## Returning to the proposal probability

Restore openings on the $R$ test as in [the first bound](argument.md#per-column-proof-and-total). With $k=21/10$, the residual after restoring openings has sum of squares at most
$$
 (1+k)\frac{500000000}{5}+(1+1/k)441000000=961000000 .
$$
The response comparison may use either choice of whole eligible low groups on the same simultaneous good event. Each column now has at most five T2 rows. All actual deviations from 4,816 are at most their positive parts. Pad to five, and use [separateCaps](Prices.lean) with $C_z=14000$, $\beta=152$. The checks cover through 85,420 and 89,920 respectively. The fixed prices are 272,021,661 and 689,144,107. With the low allowance unchanged the total charge is at most
$$
 172644886112+42000000000+152\cdot961000000+146687547343=507404433455.
$$
See [responseSum](Prices.lean). Dividing by $512\cdot10^9$ and raising to 4,096 prices the fresh proposals. Mask reuse across columns is already allowed.

For the $R$ test alone the known contributions, including this power, are below $60618969/10^{12}$. For the intersection of the large-score events, use the $V$ guarantee whenever $V$ passes. Charge the extra designated-image test and its power by at most $52840/10^{12}$ from the first proof. The rank, low and opening charges are common. Unioning those two numbers gives less than $61/10^6$. Adding the 21 remaining expectations proves the displayed inequality.

## Six unresolved blocks for restricted roots

The six blocks touching the nonlinear suffix are $6,7,8,9,15,29$. The following cases leave only their six ten-image losses in the bound. These use a **different** partition and the $R$ test alone. Let $R_*$ denote the score below and recompute the loss weights over the new parts. The exact [partition checks](partitions.log) give
$$
 \Pr[J\land H]\le\Pr[J\land R_*>500000000]
 +\sum_{b\in\{6,7,8,9,15,29\}}\mathbb E[1_J L_b]+110/10^6 .
$$

The [root digit matrix](../retained/argument.md#one-block-at-a-time) has 2,560 columns. Its first 640 columns comprise ten bands of 64, each supplying one output row. The other 1,920 columns form the tail. All ranks in this paragraph refer to the two large CRT fields. The first nine complete blocks are unchanged. For blocks 23–28 the [rank-decrement test](../shifts/argument.md#counting-eligible-t2-rows-by-local-rank) allows all rows if the restricted rank loss summed over both factors is at most two. This holds for rank at most one in each factor or when the tail spans the full image in each factor. Charge [the six earlier rank bounds](../retained/argument.md#when-the-t1-slices-still-vary) separately.

For response and partial blocks $b\in\{0,1,2,3,4,5,10,11,14\}$ the source is fixed after the local observations. The [zero-decrement criterion](../retained/argument.md#row-test) applies whenever the complement of a selected set of bands spans the local column image in both factors. There are three useful cases.

| Input hypothesis | Parts in each of these nine blocks | Images with a comparison | Actual images kept in $R_*$ |
|---|---|---:|---:|
| Tail spans the full image in both factors, including a zero matrix | One group of ten | 240 | 0 |
| Rank at most one in both factors, with two distinct active bands | A singleton and the other nine | 240 | 0 |
| Rank at most one in both factors, with only one active band and no spanning tail | Nine rows | 231 | 9 |

For the first case projection onto any local row set preserves the spanning equality. In the other cases each nonzero short root entry is a unit in both factors. Thus a nonzero row in one factor also occurs in the other. All nonzero rows in either factor are proportional, with the same support by [sameSupport](Prices.lean). Any active column spans the rank-one image in both factors wherever the local matrix is nonzero. A zero local matrix needs no such column.

With two active bands, single out one of them by a root-only rule. Its complement contains the other active band and conversely. Use the comparison separately for the singleton and for the other nine rows. This need not yield a uniform ten-tuple. The proof only adds expectations as in [separateMarginals](Prices.lean). With just one active band, use it as the complement when covering the other nine rows, and **leave its actual eight energies in each of the nine blocks** in $R_*$. In the other two cases $R_*=R$. All six unresolved blocks still use 4,816 per cell in $R_*$.

The new parts use [the additional rates and fees](partitions.log), with $D$ recomputed over the whole respective partition. The weight normalization, loss proof and five-slot inequality are unchanged. The total fees are each below 146,687,547,343. The [support control](partitions.py) checks the partition rule over every nonempty subset of the ten bands and a small-field example of proportional support. The rank statements use the mathematical argument above. This gives a smaller list of missing expectations for these root classes, leaving both their values and the response-score tail open.
