# Compression and correction on the same tape

## Tests before observing the setup

Use the [fixed input and query](README.md#scope-and-numbers) in the direct 30-variable profile. All intervals are zero-based and omit the right endpoint. Put $q=2^{32}-99$ and $R_n=\mathbb F_q[X]/(X^n+1)$. In the [shared setup](../partialrank/rows.md#inputs-and-events) write $T_0=MU$ and $T_1=S_1U_{[0,256)}$. The two CRT factors of the big ring each have degree 1,024. The sum of ranks in these fields counts directions of dimension 1,024 over the base field.

Use one prospective L0 proposal. On a response pass the 60 response rows $E$ of $S_1$ are determined independently of the setup. The ordinary opening gives 1,408 big slots determined by the input and the query. Let $O$ consist of the first five **complete** opening rows, indices 60 through 64. Row 65 also contains 128 opening slots. The rest of row 65 reads images and is left out. Set $F$ to the stack of $E$ and $O$.

For $a=0,1,2,3$ use $P_a=64a+[27,47)$ and $J_a=[16,256)\setminus(64a+[14,53))$. In each sign let
$$
 d_a^\pm=\operatorname{rank}_\pm F[:,J_a\cup P_a]-\operatorname{rank}_\pm F[:,J_a].
$$
Let $\Delta_a$ be the combined row rank deficit of the submatrix of $M$ giving exactly the images read on $J_a$ by rows 66 through 108. Set $l_a$ to zero at $\Delta_a\le16$, one at $17\le\Delta_a\le33$, and two otherwise. The global hypothesis ensures $\Delta_a\le42$.

Compute $t=\max_a(4+d_a^++d_a^-+2l_a)$. The two late bands are always eligible. To use a third band, let $r$ be the larger of the sums of the two CRT ranks of $E[0:27,:]$ and $E[27:55,:]$, over all 256 columns. Use a maximizer, breaking ties by the smaller index. The following rows give sufficient conditions.

| Repair | Number $k$ of reductions | Requirement on $r$ | Maximum $t$ for halves | Maximum $t$ for windows |
|---|---:|---:|---:|---:|
| Scalar | 2 | None | 8 | 10 |
| CRT | 2 | None | 6 | 8 |
| Scalar | 3 | 17 | 16 | 18 |
| CRT | 3 | 21 | 14 | 16 |

The [moment test](argument.md#response-moments) is separate. With the projection width and moment test fixed, one can use the first applicable row on the prospective draw. The choices use only $M$, the query and $E$. The tests impose no conditions on the later values of the products being counted. A missed draw is charged by [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) as in the [statement](README.md#scope-and-numbers).

## The opening rows and the repair

At fixed $E,O$ use the [local density proof](../partialrank/rows.md#local-density-and-digit-count) on the T0 images read by each region. The earlier space now has dimension at most 65. On the independent grid the 43 pure late rows use disjoint image sets in a given region. A prescribed row costs at least $256\cdot4677$ bits. If the gain modulo those earlier rows is below $43-l_a$, choose $43-\ell$ rows spanning the others modulo the earlier space, with $\ell=l_a+1$. At most $65+43-\ell$ slots determine each of the remaining rows. Their projected short digits have at most $2^{24\cdot256}$ choices per slot. With the density cost, signs, choice of subset and four regions, the total probability is at most the maximum applicable value of
$$
 16\binom{43}{\ell}\,2^{32768\Delta_a-256\ell(4677-24(108-\ell))}.
$$
At the three deficit limits the [margins](ranks.log) are 15,606, 10,738 and 280,302 bits.

Append the 43 late rows to $F$. This adds at most 43 to the rank on the union of columns and at least $43-l_a$ on $J_a$. The new difference is at most $d_a^\pm+l_a$. Apply [residualRank](../earlyspan/EarlySpan.lean) to the two maps on $P_a$ and $J_a$ defined by this combined matrix. It gives a linear correction on $J_a$ with exactly this rank difference as its residual dimension. Rows 65 and 109 can add at most two further dimensions per sign. Combining by CRT gives the stated $t$. See [partialRankLoss and existingCorrection](LateOnly.lean).

If only the analogous rank difference for $E$ is known, adding the five opening rows increases it by at most five in each sign. This follows by projecting the larger column space back onto the early rows. Thus zero loss on $E$ and $\Delta_a\le16$ suffice for $t\le14$ with **any** ordinary opening.

## Counting the late products first

Retain the [ordinary repairs](../partialrank/products.md#the-ordinary-observations), the [first 296 image comparisons](../partialrank/products.md#the-first-296-comparisons) and the four [unchanged rank estimates](../earlyspan/rank.md#the-two-moment-comparisons). The setup variations below restore the T0 products and the eight ordinary B0 products outside the first 640 addresses. The residual observation charge $e$ is 511 with scalar repair or 2,558 with CRT repair. After the L0 measurements, $S_1$ is fixed.

The B1 compression bands start at rows 0, 27, 55 and 82 and end before 27, 55, 82 and 110 respectively. On big addresses $8i$ through $8i+7$ a band reads all radix-16 digits of its $i$-th T1 row. Consider a nonzero dual of the chosen reductions, of which there are fewer than $q^{768}$. Suppose at least one late component is nonzero.

For this case only, expose **all 60 early T1 products**. Before exposing any late products, vary addresses $[32,256)$ subject to preserving those early products. Both binary layers at L0 are untouched. The [raw rank estimate](../partialrank/rows.md#rank-tests) gives gain at least 42 of the 43 pure late rows modulo the entire early space in each field on these addresses. Restrict to $11\le i\le26$ in the late bands. The 32 rows are $66,\ldots,81$ and $93,\ldots,108$. They lose at most one dimension per sign. Restricting also to the remaining L0 observation kernel loses at most $e$ base-field dimensions. Consequently any fixed value of this tuple has probability at most
$$
 q^{e-31\cdot2048}
$$
on the current fiber. The earlier products have become a fixed translation. This is an entropy bound on the tuple before the remaining T1 values are measured.

Now consider failure of full rank on the kernel of all T1. A dual witnessing failure has pullback in the span of the observation functionals. On $[88,216)$ keep the addresses for the 32 rows, and also keep $[224,256)$ where every B1 pullback vanishes. These last 32 addresses remove at least $12\cdot2048$ dimensions from the T1 span by the [unused-column estimate](../partialrank/products.md#removing-the-directions-unused-by-b1). The remaining rotation-stable part has dimension at most $m=98\cdot2048$. The other part costs at most $e$. These spaces are known before measuring the late tuple.

Use [the digit pivot count](../freeimage/products.md#three-reduced-b1-products) on the **late part of the dual** after subtracting the known early translation. The small factors below are the two CRT factors at width 256. In the single-factor case an affine intersection has direction space of dimension at most $m/2+e$ by [rotation separation](../unseen/argument.md#a-dimension-fact-used-twice). With both factors active use the full dimension. Choose the retained bands deterministically from the late dual.

| Activity of the late component | Retained bands $v$ | Pivot limit $D$ | Options $A$ |
|---|---:|---:|---:|
| One small factor | 1 | $m/2+e$ | 256 |
| One late band active in both factors | 1 | $m+e$ | 16 |
| Both factors, disjoint late supports | 2 | $m+e$ | 256 |

For each discarded late band enumerate 16 whole raw rows. The retained projected digit pairs determine their raw words, by shortness and recomposition. A projected pair has 256 possibilities and a single full digit has 16. The resulting union bound for this case is the largest applicable
$$
 q^{768+e-(16v-1)2048} A^D .
$$
The [six margins](ranks.log) exceed 28,000 bits. One cannot simply project a mixed relation onto its late coordinates and assume that part also vanishes. The affine translation above accounts for the early coordinates at fixed early products. With just two reductions this finishes the compression rank argument.

## When only the early product is active

Return to the fiber just after the L0 observations, **before** measuring any T1 products. Use this case only for $k=3$. On all 256 big addresses allow the four ordinary L0 binary products to change, then impose their linear observation kernels. Their multipliers have already been fixed by the preceding observations. Two width-128 products and two width-64 products cost at most $2\cdot255+2\cdot127=764$ base-field dimensions. Write $e'=e+764$. See the [binary assembly](../moving/history.hpp#L74) and [ordinary measurement order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block).

The full early band of larger combined rank $r$ has maximal point mass at most $q^{e'-1024r}$. Indeed the map to those raw T1 rows has rank $1024r$ on the first 256 addresses, and the restored B0 and T0 products see no net change. Imposing the residual observations loses at most $e'$ dimensions. This argument allows different row bases in the two signs.

Let $p$ be the combined rank of the whole early matrix. The two bands leave only rows 55 through 59 uncovered, giving $p\le2r+10$. The other 50 rows of $S_1$ cost at most 100 more directions. As above every B1 pullback vanishes on $[224,256)$ and the restriction of the T1 observation span there has at least 24 directions. Hence its rotation-stable part after imposing vanishing has dimension at most
$$
 m'=1024(76+p).
$$
The additional $e'$ observations cost at most $e'$ even after imposing vanishing, by the same quotient argument as for the late case. The observation spaces are known at the L0 fiber.

There are fewer than $q^{256}$ duals supported only on the chosen early band. This time **every row of the band** contributes digits. One active small factor gives at most $256^{m'/2+e'}$ projected patterns. Two active factors give at most $16^{m'+e'}$ full patterns. Each determines the raw tuple. Sum the point-mass bound over these possibilities. The probability is at most
$$
 q^{256+e'-1024r}\max\{256^{m'/2+e'},16^{m'+e'}\}.
$$
Using $q^{1000}>2^{31999}$ leaves at least 6,328 bits at $r=17$ with scalar repair and 22,750 at $r=21$ with CRT repair. The bound improves with $r$. See [bandChoice, shortMargin and shortMarginBoth](LateOnly.lean). In particular $p\ge43$ or $p\ge51$, respectively, suffices by itself for this step.

Both support cases refer to the same failure event on the final kernel. We bound them on their respective earlier fibers and add the bounds after averaging. There is no product of independent success probabilities. On success the $k$ reductions are jointly uniform on their base-field output space given the preceding measurements, by the affine fiber count. The [Lean file](LateOnly.lean) gives the finite fiber identity and the corresponding two-stage surjectivity argument.

## Projected outputs

Before observing B1, every specified pattern of the [20 binary slots](../unseen/argument.md#the-available-data) determines the chosen reductions and has mass at most $q^{-256k}$. For each of the last four outputs use the correction above and the [binary list](../partialrank/products.md#four-final-outputs). The remaining scalar charge is $P_*=e+255+2047+5\cdot511$, unchanged even for $k=2$. Each nonzero dual supported inside a half is active on both small factors at width 128. The probability of any bad projection of width $n$ is at most
$$
 N\,2^{P_*+1024t}/q^{256k-n}.
$$
Use $(n,N)=(64,8)$ for halves or $(23,384)$ for [windows](../freerows/windows.md#projecting-23-coordinates-at-a-time). At the stated limits these cost less than $2^{-772}$ and $2^{-31}$ respectively. The [integer checks](ranks.py) include the extra rank costs and first-passing factor 1.009 in the existing $2^{-30}$ allowance. One more residual direction breaks each list estimate. With two reductions the old charge for seven whole unpreserved rows would already exceed one for halves.

## Response moments

At each of the five starts $s=0,4,5,6,7$ take rows $s+4j$ for $0\le j<14$. Consecutive pairs in this order share a fresh mask. In the weakest test each pair must have rank two over both factors. Integrate the ten late products given the early products by the [existing rank test](../earlyspan/rank.md#the-two-moment-comparisons). Apply Hölder to the seven whole pairs for the [middle estimate](../shiftprice/modes.md#groups-and-retained-masks). For the high spectrum take seven pairs, the ten late products and at most four singles, as in the [equal-column bound](../shiftprice/earlier.md#splitting-the-high-pair). The proof uses these projections separately and needs no equal-column hypothesis once the projections hold.

Alternatively, within each layout suppose the rows are copies of representatives independent in both factors, each used at most $h$ times with $1\le h\le4$. Require distinct representatives within each pair. In the [word read bound](../rotloss/average.md#how-many-factors-use-a-digit) a raw word now enters at most $2mh$ sites for $m$ labelled occurrences. Each single site still uses independent digits from distinct words, with the original joint packing for two outputs of a pair. For the high spectrum sort the labels and distribute them cyclically among five groups of sizes 3, 3, 3, 3 and 2. No group repeats a representative. Add two distinct late rows to each group. The existing spectrum allowance for 5, 5, 5, 5, 4 applies.

The [calculator](costs.py) uses eleven usable L1 blocks, recomputes the middle envelopes at orders $8,4,8/3,2$, and retains the [mixed and raw terms on a shared draw](../shiftprice/joint.md). It evaluates the [same reciprocal calculation](../earlyspan/rank.md#probability-calculation) by direct tariff moments and with rounded column costs. Both give the [same ten ceilings](costs.log). The 1% comparison is a research diagnostic for one joint event.
