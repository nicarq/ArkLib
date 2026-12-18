# Keeping the compression measurements fixed

Use the [family, notation and early and late row certificates](rows.md). An observation here always means a measurement on the **same** setup tape. At fixed earlier observations each new linear measurement leaves a uniform affine fiber. A loss of rank on that fiber puts a nonzero dual pullback in the earlier observation span. Evaluate the probability of a failed test before imposing success of the test. Use separate uniform comparisons for different moments.

## Eight ordinary B0 products

In the [actual placement](../moving/history.hpp#L120), address $11s+u$ in B0 reads slot $u$ of all eight images $T_0[128b+s]$, for $0\le b<8$. All 64 images for $77\le s\le84$ belong to $D$ and are independent. Vary the 88 big entries at those addresses, compensating the sum at 2,559. They avoid the first 640 tape entries and preserve T0 and the ordinary root response. They can affect D0, which is charged separately.

Here we need surjectivity onto **ordinary**, unreduced products, a total of $8\cdot511$ field coordinates. A nonzero output dual consists of eight sequences $c_b$ of length 511. The pullback of each on one width-256 multiplier $x$ is $H(c_b)x$ for the Hankel matrix $H(c)_{ij}=c_{i+j}$ with $0\le i,j<256$. Put $r=\max_b\operatorname{rank}H(c_b)>0$.

A sequence with rank at most $r$ has at most $q^{4r+2}$ possibilities. For $r<256$, the first $r+1$ rows have a nonzero dependence, with fewer than $q^{r+1}$ choices. Its 256 consecutive shifts are independent equations in positions 0 through $255+r$ by the leading nonzero coefficient. That leaves at most $q^r$ choices. The last $r+1$ rows give the same bound on $255-r$ through 510. These intervals cover the sequence. For $r=256$ the unconstrained count already suffices. Thus the number of duals at maximum rank $r$ is at most $q^{48r}$.

Retain just ten lower radix-eight planes of the eight native groups for each of the eight residues. This gives 640 separate vector equations. On an independent digit grid, fix the other seven bands in each equation. In a band attaining rank $r$, at least $r$ independent grid digits are then forced, of probability at most $8^{-r}$ per equation. These equations use disjoint digits. The [grid comparison](../shiftprice/earlier.md#from-raw-t0-images-to-16-consecutive-outputs) costs at most $(2^{32}/q)^{8\cdot8\cdot2048}<2$ by Bernoulli's inequality. Therefore failure has probability at most
$$
 2\sum_{r=1}^{256} q^{48r}8^{-640r}<2^{-382}.
$$

Choose an $F$-linear right inverse using only those 64 images. For any variation on the first 256 addresses first repair all B0 products using that inverse and then subtract the total variation at 2,559. This produces an $F$-linear change. Its projection to the first 640 entries is the original change. D0 may see **both** the original and the repair, and still costs at most 511 scalar observations. We use rotation invariance only for maps whose relevant coordinates were unchanged by this repair.

## The mixed low and middle moments

The [row selection](../characters/rows.md#which-rows-are-needed) needs at most six distinct T1 values in 68 through 108 outside 71, 82, 93 and 104. We need them uniform after the [L0 observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block), before T1. Fix such a tuple and a candidate active row $x$ of a nonzero dual on it.

The [placement check](positions.log) gives an $i\in D$ whose eleven slots are wholly within columns 32 through 255 of $x$, with $i\bmod128\ge24$ and outside 77 through 84. Reveal all the other T0 images, leaving $T_0[i]$ uniform. Vary columns 32 through 255 with the repairs above. These variations see B0 multipliers only at residues 2 through 23 and the auxiliary residues. They miss both binary levels of L0. The residual D0 map is known without the hidden image.

Remove the eleven hidden column indices. Every row in the tuple has at least 22 positions from $D$ before removal. For each row choose a distinct remaining column reading an image in $D$. Their square minor is independent of the hidden image and invertible except on mass $2\cdot6(8^{10}/q)^{256}$ by the [diagonal argument](rows.md#late-rows). At a failed rank test take a residual D0 functional. Its values on these columns determine all the T1 dual functionals by the invertible minor. This costs $q^{511}$ choices in total.

On each hidden column the remaining equation reads the pullback through multiplication by a single short slot in the active row. All other entries in that column are known. Two different short slots have unit difference in the big ring, so a nonzero active functional distinguishes their pullbacks. Thus all eleven slots, and hence the whole hidden image, are recovered. Its probability cost is $q^{-2048}$. The common preselection loss is bounded by
$$
 6\sum_{j=1}^6\binom{41}j
 \big(12(8^{10}/q)^{256}+q^{511-2048}\big)<2^{-483}.
$$
The hidden-image step only counts failures of the rank test. In applying the resulting comparison, expose the ordinary L0 observations including T0, then use the uniformity of the T1 tuple on that observation fiber. This justifies the [weighted character calculation](../shiftprice/joint.md#low-digit-cancellation-with-the-raw-term-present).

## Three reduced B1 products

Let $I=\{10\le i\le26:27+i\in R\}$ and $h=|I|$. In the [four-band layout](../law/prefix.hpp#L7), bands 1, 2 and 3 read the T1 rows
$$
       27+i,\quad55+i,\quad82+i
$$
on the eight big addresses $8i$ through $8i+7$. They supply complete radix-16 strings for these rows.

After the L0 observations the $3h$ raw T1 rows have scalar rank at least $3h\cdot2048-511$. Indeed the adjustments on $J_0=[53,256)$ realize all these early and late outputs, the B0 repair leaves them unchanged, both L0 binary levels are untouched, and D0 costs at most 511. Hence a specified tuple has probability at most $q^{511-3h\cdot2048}$. This rank statement is used **before** measuring T1.

Next measure all T1 and test the three reduced B1 products for full scalar rank 768. A failure gives a nonzero dual with at most $q^{768}$ choices. Restrict its pullback to the $8h$ displayed addresses with the same B0 and root repairs. They start at 80. At fixed L0 data the possible pullbacks lie in a known space $W+E$. The T1 observations have rotation-stable span $W$ of dimension at most $m=2048(53+d)$ because there are three common templates, $d$ modified rows, five opening rows and 45 late rows. They read only the original addresses. D0 contributes $\dim E\le511$. No B1 value has been revealed.

Use the [two field factors of the small ring and the dimension bound](../unseen/argument.md#a-dimension-fact-used-twice). A functional supported on just one small factor has pullback in a space meeting $W+E$ in dimension at most $m/2+511$. This statement is applied only when one factor is active. For both active factors retain the full space. Resolve each dual by one of these disjoint cases.

| Active factors | Raw bands left to recover | Base-field pivot limit | Choices per pivot |
|---|---:|---:|---:|
| One | 1 | $m/2+511$ | 256 |
| Both, some band active on both | 1 | $m+511$ | 16 |
| Both, disjoint band supports | 2 | $m+511$ | 256 |

For one factor pick a band active on it. For a common band undo the invertible multiplier on the whole ring. For disjoint supports pick one band per factor and keep **both**. Enumerate the other raw bands at cost $q^{2048h}$ each. Subtract their known contributions. In the disjoint case the two selected bands affect separate projections, so the two projected digit strings map injectively to the full pullback. Take the inverse image of the observation space in these strings. In every case this is an affine space of dimension bounded by the table. Use pivots in the **digit** coordinates of that space. A full digit has 16 options, a projected pair at most 256, and its projection distinguishes both short digits. Recomposition recovers each selected raw word.

If a line retains $v$ bands, allows $L$ pivots and $A$ choices per pivot, its upper bound including all candidate duals is
$$
   q^{768+511-2048hv} A^L.
$$
Select the line and bands deterministically from the dual, so the maximum of these costs suffices. [All six layouts](errors.log) give less than $2^{-20000}$. We never infer that a mixed dual vanishing on the kernel has components that separately vanish there.

## The first four outputs of block 29

On the resulting fiber the three B1 reductions are jointly uniform. Before observing them, any one pattern of the [twenty binary slots](../unseen/argument.md#the-available-data) costs at most $q^{-768}$. Those slots contain the bits of the four reduced B1 products and D1. The packing is invertible.

Consider **one output at a time** for $a=0,1,2,3$. Vary its twenty addresses $64a+27$ through $64a+46$. Use $J_a$ to repair the early T1 rows, then $J'_a$ for the 45 late rows. Inside this same output the repairs use only offsets 0 through 13 and 53 through 63. Those multipliers are known from T1, the consistency term and zero padding. They translate the dual pullback by a known vector. The B0 and root repairs miss all 640 T2 addresses. These choices can all be made before the B1 reductions.

| Observations still to preserve | Scalar cost |
|---|---:|
| D0 | 511 |
| First L0 binary product on B0 bits | 255 |
| High part of the L1 response relation A1 | 2,047 |
| Four ordinary B1 products and D1 | $5\cdot511$ |
| T1 rows 60 through 64 | $5\cdot2048$ |

Every change starts at address 16 or later. The other L0 binary products and both L1 binary levels read only earlier addresses. Their multipliers stay fixed on the kernels of the listed measurements and preserved products. The reduced A1 equation is fixed given T1. The high part suffices. All linear functionals in the table are known before the B1 reductions. The last row still has a rotation-stable span because the T1 compensation on the first 256 entries is big-ring linear.

Complete the observations to fix the source of block 29. Apply the [binary list argument](../unseen/argument.md#step-3-the-binary-list) on the variation just constructed. If that output loses rank, its bits lie on a list determined by the earlier span and the active dual. Both active factors permit 15,608 scalar bit pivots. For one active factor the last row costs half, giving 10,488 projected bit pairs. Counting four outputs yields
$$
   4(q^{128}2^{15608}+2q^{64}4^{10488})/q^{768}<2^{-1540}.
$$
Outside this event each output separately is uniform on its final affine fiber. The calculation does not require the four outputs jointly uniform. [The numerical bound](README.md#numerical-calculation) uses four singleton groups.
