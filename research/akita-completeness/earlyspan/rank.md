# How many directions need repair

## Early tests

Use the [input assumptions](README.md#which-inputs-are-covered) and the [corrected slot order](../partialrank/rows.md#inputs-and-events). Denote the first two image vectors by $T_0=MU$ and $T_1=S_1U_{[0,256)}$, with a single uniform setup tape $U$. The field has order $q=2^{32}-99$ and the two big CRT fields each have degree 1,024. Intervals omit the right endpoint. At fixed L0 masks on a response pass, the first 60 rows $E$ of $S_1$ are fixed independently of $T_0$. Apply the following tests **before** observing $T_0$.

1. **Compression.** Require rank 16 in both fields on columns $[32,256)$ for rows $[38,54)$. The same argument works with $[11,27)$ in place of this set. Choose one common set for both signs using only $E$.
2. **Moments.** For each start $s=0,4,5,6,7$ use the rows $s+4j$ for $0\le j<14$. For multiplicity one require full row rank in both signs. For multiplicity three split this list into consecutive runs of lengths 6, 6 and 2. Require full row rank within each run in both signs. The proof also works with any partition of the seven whole consecutive pairs into groups of 3, 3 and 1 pairs, fixed using only $E$.
3. **Correction.** For each $a=0,1,2,3$ compute the number $t_a$ below. It must fit the chosen [limit](README.md#which-inputs-are-covered). Use the same repair method, projection width and multiplicity for the whole bound.

Put $P_a=64a+[27,47)$ and $J_a=[16,256)\setminus(64a+[14,53))$. In each sign let
$$
p_a^\pm=\operatorname{rank}_\pm E[:,J_a],\qquad
d_a^\pm=\operatorname{rank}_\pm E[:,J_a\cup P_a]-p_a^\pm.
$$
Let $\Delta_a$ be the combined deficit of the rows of $M$ whose images occur in slots $J_a$ of pure late rows 66 through 108. It is at most the global deficit 42. For each sign choose the smallest permitted late loss $l_a^\pm$ from the following table. The last column is a lower bound on the exponent of the reciprocal failure probability including both signs and all four regions.

| Upper bound on $p_a^\pm$ | Upper bound on $\Delta_a$ | Late loss $l_a^\pm$ | Margin in bits |
|---:|---:|---:|---:|
| 60 | 17 | 0 | 21,543 |
| 60 | 35 | 1 | 22,264 |
| 42 | 42 | 1 | 7,823 |
| 60 | 42 | 2 | 395,375 |

The test is
$$
 t_a=14+d_a^++d_a^-+l_a^++l_a^- .
$$
For example, if $d_a^+=d_a^-=0$ everywhere, scalar repair always fits 18. Either repair fits 16 if all the early ranks are at most 42. The table is sufficient. Failing it says nothing about actual rejection.

## Five possible values for a pivot

The [local density proof](../partialrank/rows.md#local-density-and-digit-count) compares just the images read on $J_a$ with independent uniform big entries, at cost $q^{1024\Delta_a}$. We use it once on the whole rank event. Enlarge centered field words to the grid $[-2^{31},2^{31})$ at total cost below two. Distinct late rows use disjoint sets of images on each region. A specified row in one field determines every short slot by the [short-pair argument](../partialrank/rows.md#a-sufficient-test-using-the-root-alone).

The ten low radix-eight digits sum with place values to $b$ with $-2^{30}<b<2^{30}$. The top digit $v$ must give a word $b+2^{30}v$ in the grid. It has four possible values for each $b$, namely $-1,0,1,2$ when $b<0$ and $-2,-1,0,1$ otherwise. These are two different counts.

* For a prescribed value the conditional probability is at most $1/4$ even if we fix only some low digits. Thus a specified pattern costs three bits per low digit and at least two per top digit. Each slot has eight native layers of 256 digits apiece. The [enumeration](rankcost.log) gives at least $256\cdot4677$ bits per row.
* When listing possible pivot slots before seeing any digits, the top digit ranges over **five** values. Using four here would require fixing the carry. At most 56 slots per row on $J_a$ have no top layer. Each other slot has one such layer. A set of $w$ pivots has at most $2^{256\cdot24w}(5/8)^{256(w-56)_+}$ patterns.

For the desired loss $l$ set $\ell=l+1$. If the 43 rows gain less than $43-l$ directions modulo the early rows, some $43-\ell$ rows span the rest modulo the early rows. Fix these spanning rows on the independent grid. In the selected sign a remaining row lies in a fixed subspace of dimension at most $w=p+43-\ell$, using the table's upper bound $p$. A choice of pivot coordinates determines that row. Enlarge to $w$ pivots if necessary. The pivots depend on the span alone and need no union over possible coordinate sets.

A union over the choices of missing rows, signs and regions gives the upper bound
$$
 16\binom{43}{\ell}
 2^{32768\Delta_a-256\ell(4677-24w)}
 (5/8)^{256\ell(w-56)_+}.
$$
Use the worst applicable bound over the eight choices of region and sign. Their tests are fixed by $M,E$ before observing any images. For $p=42$ and $\ell=2$, at least 27 of 83 pivot slots contain a top layer. The old bound without the last factor exceeds one. Even $(5/8)^{27}<2^{-18}$ leaves more than 7,000 bits. See [topMultiplicity, topPivots, saving and newMargin](EarlySpan.lean) and the [integer margins](rankcost.log). The union costs less than $2^{-7000}$.

## The two moment comparisons

Use the [four unchanged rank comparisons](../partialrank/rows.md#rank-tests) with the global deficit. Mixed characters, ten late rows, the raw entropy comparison and the unused columns have margins of 22,757, 7,416, 51,700 and 2,555,869 bits. Each of the first two uses only $T_0$ and the independent L0 coins. Repair on $[1408,2560)$ leaves the first 256 tape entries uniform at that point. In particular the ten selected late products are jointly uniform **given** the 14 selected early products, since those ten rows are independent modulo the span of the 14 in both signs. This does not require independence within the early span.

For the [middle moments](../shiftprice/modes.md#groups-and-retained-masks) first integrate the late products. With grouped early rows use Hölder across the three runs of whole blocks. Each run is a projection to independent products. The [digit read count](../rotloss/average.md#how-many-factors-use-a-digit) is at most $2m$ per raw word for $m$ labelled occurrences within a run. This gives multiplicity three on the early products and one on the late products. When all 14 are independent use a single run. Keeping the pairs intact here ensures the two cells sharing a mask enter the same site estimate.

For the [high contribution](../shiftprice/earlier.md#splitting-the-high-pair) use the layout at the high position. The [group spectrum estimate](../pairenergy/spectrum.md#uniform-images-in-small-groups) needs only separate uniform groups. Split the two groups of six into five and one each. There are now groups of sizes 5, 5, 1, 1, 2. Attach four late rows to each singleton and two to the last pair. This gives 5, 5, 5, 5, 4. For literal copies of independent templates a second check sorts the labels and takes every third one, giving 5, 5, 4 with distinct labels per group, plus two late groups of five. Either grouping fits the same 212,560 spectrum ceiling with up to four additional singles. With full independence the same argument is available. The front uses [eleven usable blocks](../shiftprice/earlier.md#from-raw-t0-images-to-16-consecutive-outputs) by activity. The [mixed comparison](../shiftprice/joint.md#low-digit-cancellation-with-the-raw-term-present) needs only the unchanged mixed rank test. High and middle positions can use different projections and are never declared independent of one another.

## What the correction costs

Keep the [ordinary repairs and first 296 comparisons](../partialrank/products.md#the-first-296-comparisons). Retain three B1 bands on big addresses $8i$ through $8i+7$ for $11\le i\le26$. The selected early band reads either $27+i$ or $i$. The two late bands read $55+i$ and $82+i$. The raw rank comparison loses at most one direction per sign among the 43 pure late rows modulo all early rows on $[32,256)$. Hence the 48 selected raw images have scalar rank at least $47\cdot2048-e$ after the earlier observations, with $e=511$ for scalar repair and $2558$ otherwise.

The [joint dual count](../partialrank/products.md#three-or-four-b1-reductions) uses the same 128 addresses and 16 complete rows per band for either early choice. The CRT route removes 12 invisible dimensions on $[224,256)$. The smallest of the six margins is 36,874 bits. Off the rank failures the three reductions give 768 uniform base-field coordinates on the residual fiber. A prescribed pattern of the twenty binary slots determines those reductions.

Fix a region and sign. Regard the early columns on $P_a$ and $J_a$ as maps $f$ and $g$ into the space of early outputs. There is a linear correction on $J_a$ leaving residual rank exactly $d_a^\pm$ by [residualRank](EarlySpan.lean). To see why the same count works with the late rows present, append all 43 late rows to both maps. On the union of columns they can add at most 43 to the rank. On $J_a$ they add at least $43-l_a^\pm$. Apply the lemma to these **combined maps**. Their residual rank is at most $d_a^\pm+l_a^\pm$. Rows 60 through 65 and 109 add seven more per field. Combine the two corrections by CRT. Thus $1024t_a$ scalar directions suffice. A single change preserves both sets of rows up to this cost.

Use the [binary list](../partialrank/products.md#four-final-outputs) separately on each output. The remaining scalar cost is $P_*=5368$ for scalar repair or $7415$ for CRT repair. Each projection lies in one half, so every nonzero dual is active in both small factors. With $t=\max_a t_a$, width $n$ and $N$ projections across the four outputs the exception is at most
$$
 N\,2^{P_*+1024t}/q^{768-n}.
$$
For halves $(n,N)=(64,8)$ the exponent in the numerator apart from $N$ is at most 21,752. For [weighted windows](../freerows/windows.md#projecting-23-coordinates-at-a-time), $(n,N)=(23,384)$, it is at most 23,800. These are the four limits in the [statement](README.md#which-inputs-are-covered). See [windowsPay and narrowWindow](EarlySpan.lean). At the worst allowed cost, increasing the width to 24 exceeds the reserved probability budget. Adding a residual direction at width 23 makes this estimate exceed one.

## Probability calculation

The [rank calculation](rankcost.py) includes the paired-mask exception, ordinary products, the rank comparisons, duals and projected outputs. Their combined cost after a factor of 1.009 is below $2^{-31}$, within the existing $2^{-30}$ allocation. For unspecified inputs charge a missed early test separately by [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). All uses of local projection occur on nonnegative comparisons, discarding unrelated stop indicators before averaging. A successful earlier selection never licenses fresh independent digits.

Apply the [fourth-power bound](../shiftprice/joint.md#charging-an-exhausted-search) with the within-column moments from [joint](../shiftprice/mask_cross.py). For the 32 affected cells use [two halves](../partialrank/README.md#pricing-two-halves) or [96 windows per output](../freerows/windows.md#preserving-the-energy-exactly). Their tariffs apply to the original packed energies by convexity, with no independence assumption across windows. Both calculations keep the same 296 earlier comparisons.

The [calculator](prices.py) uses the upward-rounded reciprocal, tail, reserve and changed-column fourth norms from the [replayed tariff calculation](../freerows/pricesliced.log), and the [unchanged column bounds](../freeimage/rejection.py). The baseline is 512,338,400,688 for halves or 513,804,708,048 for windows. For the variable term divide the sum of the products of the column norm ceilings and the normalized complete fourth moments by $509440000000-(18/25)\cdot\text{baseline}$. Multiply by the reciprocal norm and $(200/199)(7/2500)$. Add tail and reserve. The [four totals](prices.log), rounded up to parts per million, are 6,149 and 6,845 for halves, 6,514 and 7,233 for windows.

The [second calculation](direct.py) reconstructs the tariff moments from the digit distributions and recomputes the reciprocal and fixed charges before rounding the sum. It reuses the same moment and tariff libraries. Its [four totals](direct.log) are five parts per trillion lower in every case. Both methods give the same ceilings in parts per million.
