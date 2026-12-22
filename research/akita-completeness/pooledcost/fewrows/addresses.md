# Which native labels suffice

Use [the fixed experiment](../../historymass/README.md#experiment) and the original [six response slots](../../reference/model.py#L41). Put $F=\mathbb F_q$, $q=2^{32}-99$ and $R_n=F[X]/(X^n+1)$. The native multiplication $T_0=MU$ uses 1,024 rows and 2,560 columns over $R_{2048}$. Assume the two rank losses on deleting the first 640 columns sum to at most two, with at most 23 zero rows. An active label i is a nonzero row of M. Its product alone is uniform on $R_{2048}$ by [the short entry property](../../retained/argument.md#scope). There is no independence assumption across products.

The eleven slots of i start at $16768+11i$ in S1. Divide this by 256 to get the row r and slot j within that row. A label is complete in the row if $j\le245$. Choose the first suitable active labels in the following tests using only the request. All counts are checked by [live_labels.py](live_labels.py) and printed in [its log](live_labels.log). Each test makes its own choices.

## Whole groups and opening rows

* For each of blocks 0–5, 10 and 11 there are at least 43 complete labels with $65\le r\le108$ and $64b\le3j\le3(j+10)+1<64(b+1)$. Both low and middle digits of the selected response slots are in the block. Use its row's mask in [the two-mask calculation](../fullgroups/products.md#responses-away-from-the-suffix).
* Each block b in 23–28 has at least 45 candidates in whole interior products with $r\ge66$ and $8b-124<r<8b-116$. Use the [zero-readout estimate](../fullgroups/products.md#later-products) on one such row. Blocks 12, 13 and 16–22 keep [the comparison for every request](../../exterior/argument.md#which-images-are-covered).
* On blocks 14 and 15 require in addition $8\mid j$. There are 86 complete aligned labels in rows 65–95 and 37 in rows 96–108. In block 14 use offsets $2(r-64)$ and $2(r-64)+1$ for the [partial opening](../fullgroups/opening.md#a-common-list-of-four-base-field-values). The even chunks of the first offset still give the eight digit planes of the first extension component. At the Boolean specialization take slot j. It is the first slot of a label and hence uses layers 0–7 in its first group of 256 words. The four-time slope matrices, the disjoint sets of words and their ranks have exactly the same count. The omission in the nine-target argument still uses only M.
* For [the two projector comparisons](../partials/exposure.md) use the same pair of offsets in block 14 and $2(r-96),2(r-96)+1$ in block 15. In either case the first eight slots of the chosen label are one Boolean specialization of the five high slot bits as required in [the point argument](../partials/phase.md). The test at width at most 508 uses all eleven slots as Boolean vertices. The positive-rank lists in block 15 use the unchanged early readouts.

## First four targets of block 29

For each of the 43 rows 66–108 there are at least 14 complete labels avoiding **all four** sets $64a+[12,22)$, $0\le a<4$. These label sets are disjoint across rows. Losing two entire sets would require at least 28 inactive labels. Choose 42 surviving rows and one such label in each. Use these rows in place of rows 66–107 throughout [the mask calculation](../maskrank/README.md). The degree bound uses only the changed tap indices, and the [two top layers](../maskrank/slots.md#the-two-top-layers) use only offsets within a complete label. Each chosen row has its own independent mask. All other masks stay fixed in the comparison. This leaves the rank estimates and the price of the common exception unchanged.

## Last six targets of block 29

Use [the observations and placement](../jointten/high.md#which-observations-fix-the-source) through the definition of $Y=T_1[108]_{[1024,2048)}$ and $Z=T_1[109]$. We compare the first 64 coefficients of all six targets jointly and separately their last 64. This permits projected observations without requiring a complete label in row 109.

First, [the uniform reduction in one band](../jointten/high.md#one-uniform-reduction-among-the-eight-bands) still costs less than $2^{-8190}$. Its proof uses the sum of ranks over eight bands and requires at least one active label anywhere, so the maximum band rank is at least two.

Row 108 meets **24** labels, each on at least four slots. Choose any active one among these and four of its slots in the row. After observing $T_0$, failure of the product to vary on one specified large component puts the row multiplier in a fixed annihilator of dimension at most two over that field. Project to those four slots. Two pivot entries suffice, each determining both digits at distance 1,024 by $2\cdot7^2<q$. Consequently there are at most $8^{4096}$ tuples. Each fixes 8,192 distinct native digits. On the complete centered grid, sample lower layers first, with each prescribed lower digit costing $1/8$, then tops with conditional atom at most $1/4$. The raw exception is at most
$$
       8^{4096}(2^{32}/q)^{2048}4^{-8192}.
$$
Outside it Y is uniform given $T_0$ **before** the ordinary readouts. A varying component alone gives every possible half.

As in the earlier exposure take $L=[32,256)$, $H=[256,640)$. Fix the first 32 entries and the 6,646 ordinary measurements after $T_0$. The direction V of the remaining projection to $L\times H$ has codimension at most 8,694 and is known given $T_0$ before the answers. Put $W=\pi_L V$, $H_0=\{x:(0,x)\in V\}$ and $D=H_0^\perp$ of dimension h. Thus $\operatorname{codim}W\le8694-h$. Allow only variations of W supported on the 31 slots $K=[153,184)$. Their codimension t **within those slots** satisfies $t\le8694-h$ by restriction.

Use [the prediction of the projected slots](../jointten/high.md#predicting-projected-slots) directly on this restriction. No variation outside K is required since we only ask for the rank of Z here. The annihilator is fixed given $T_0$. The 31 slots still determine 31 bits of every word in the selected band. On good $T_0$ each projected sequence at either sign costs at most $(2/q)^{256}$ before the ordinary measurements. Outside raw loss $2\cdot 2^{31+3\cdot2048}(2/q)^{256}$ the two rank losses sum to at most $t/4$. Thus the rank r of Z on W satisfies
$$
                  4r\ge8192-t\ge h-502 .
$$

Next expose L, which fixes the source along with the masks and point. A nonzero relation in either half comparison on $H_0$ uses **both** small components at some active target, by the degree-64 factors and the monomial shift between halves. Its pullback belongs to D. At that one target project D to offsets 0–3 for Y if $h\le2700$, and to offsets 4–11 for Z otherwise. Undo the common multiplier and the packing. There are at most $q^{128}16^h$ digit lists per target including both halves, since the unrestricted multiplier count already includes both. Recomposition determines the corresponding reading. The small-h list is fixed given $T_0$ and costs $q^{-1024}$ per reading before ordinary observations. In the other case the law of Z before exposing L costs at most $q^{-r}$ per reading. In both cases 32 times the relevant rank is at least $4096+4h+2500$ by [FewLabels.lastSix](../pool/modules/FewLabels.lean).

The [integer check](live_labels.py) includes all six targets, density and the earlier selection factor 1.000421. The total selected loss is below $2^{-1759}$. On the surviving fibers translation yields the two uniform half laws. Apply [the convex bound at twice the half energy](../eightrows/excess.md#whole-groups-and-split-images) and average the two prices. Neither comparison is conditioned on the other half's value.
