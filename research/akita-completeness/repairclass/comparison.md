# Full comparisons for 300 images on a high-rank class

Fix an admitted root and any ordinary query independently of the [honest ideal setup and coins](../overlap/argument.md#statement-and-scope). Use the single shared tape and the [73,231-byte schedule](../refs/schedule-catalog.tsv#L94) as given. Write $q=2^{32}-99$, $F=\mathbb F_q$, $R_n=F[X]/(X^n+1)$ and $M$ for the $1024\times2560$ matrix of root digits in $R_{2048}$. Ranks $r_+$ and $r_-$ are those of M over the two large CRT fields. Assume the following three properties of the fixed input.

1. Columns 1,408 through 2,559 span the column image in each field.
2. $\Delta=2048-r_+-r_-\le47$.
3. At least one column from 43 through 169 is nonzero.

No particular rows have to be active. The two tail identities may differ. The third condition enters only at block 15.

**Claim.** Use one raw proposal per earlier level, retaining passes where necessary. There is a common submeasure on which each of blocks 0 through 28 has a comparison with ten uniform outputs in $R_{128}$ jointly, allowing a structural zero block. Each of the ten outputs of block 29 separately has a comparison with a full uniform element of $R_{128}$. The lost mass costs less than $2^{-123}$ even after transfer through L1. On the retained part use the ordinary first-passing factor for nonnegative integrands. Different groups can use different observations. In particular this gives the sizes of all 39 groups used for the [image cost](../signed/README.md#image-costs-on-the-prefix), subject to the zero convention below.

A comparison means that for each group the integral of a nonnegative function of that group, on its nonzero-source branch, is bounded by its integral under the stated uniform law. More precisely one may average uniform means over the corresponding earlier local fibers with their raw probabilities. The structural zero branch has actual value zero on those local observations. On such a branch a centered **upper** charge with positive reference mean may use deviation zero. For a centered sum bounding the excess of an increasing price, replacing a zero group by its reference mean before taking the positive part is safe. The bound does not assert independence across groups or a conditional law after selection.

## Blocks with no nonlinear suffix

Exposing $T_0=MU$ leaves $U_{[0,640)}$ uniform. In fact every change below address 1,408 has a linear repair on the tail, separately in each CRT field. Use the [full tail case](../exterior/argument.md#which-images-are-covered) in blocks 0–5, 10–14 and 16–28. After $T_0$ a response or opening source in those blocks is fixed using the early coins. A nonzero short entry is a unit. Each T1 block source is determined by some scalar rank d of linear observations, with $d=0$ or $d\ge1024$. At positive d the short-pair list after projecting a failed dual to one row and one active factor costs at most
$$
              20q^{64}(33^2/q)^d<2^{-19450}.
$$
At rank zero the source here is zero. Allow this bound for each of the 24 blocks.

## Blocks 6 through 9

Use the [ordinary B0 products](../partialrank/products.md#the-ordinary-observations) and [two-mask list](../response/response.md#a-list-and-two-masks). For each block b and physical output row a we offer two strips of big entries in $64a+[0,64)$. The table gives the scalar cost d remaining after preserving $T_0$ and B0, and the required number h of slots from a single raw image.

| Offsets | d | h |
|---|---:|---:|
| $[4,64)$ | $2047+511+255=2813$ | 9 |
| $[32,64)$ | $2047+511=2558$ | 8 |

For both strips exclude images whose residue modulo 128 lies in $\{\lfloor(64a+k)/11\rfloor:4\le k<64\}$. These are the raw inputs to the B0 map on the larger strip. For other i write $16768+11i=256r+j$, $0\le j<256$. Require $r<109$. For a strip starting at t count the indices $j\le l<\min(j+11,256)$ for which $t\le3l-64b\le62$. Thus the strip contains both of the first two response planes at l. Use the union of the two candidate sets where this count is at least h.

| b | Minimum candidates over a | Distinct candidate residues at least 59 over all a |
|---:|---:|---:|
| 6 | 48 | 7 |
| 7 | 52 | 8 |
| 8 | 52 | 8 |
| 9 | 48 | 8 |

For each b choose eight auxiliary residues in $[59,128)$ disjoint from the displayed candidate residues. Require all eight lifts of each auxiliary residue to belong to a fixed pair of row bases of M. There remain at least $69-8-\Delta\ge14$ eligible residues. As in [the rank calculation](../freeimage/products.md#eight-ordinary-b0-products), these 64 raw images are jointly uniform and give a right inverse for the eight ordinary B0 products except on mass below
$$
                 2\sum_{r=1}^{256} q^{48r}8^{-640r}<2^{-382}.
$$
This inverse changes only addresses $11s$ through $11s+10$ of auxiliary residues s. The tail repair misses B0 and all targets. Thus the first 640 setup entries are free after fixing $T_0$ and the ordinary B0 values. This statement precedes observation of the ordinary A0 relation and D0. Their charges remain in d because the CRT repair can change the unreduced products.

For fixed a extend the span of the conditioning rows, namely the raw B0 inputs on the larger strip and the auxiliary images, to a row basis in each field. Among rows outside this conditioning set at most $\Delta$ are omitted by at least one extension. Some candidate i therefore has a uniform image given the conditioning images. Choose it and its strip from M alone. Given $T_0$ on auxiliary success the ordinary B0 values are uniform, so they can be held for the list count without changing this uniformity.

On the chosen variation, repaired for B0 and $T_0$, A0 and D0 have known maps depending only on the fixed input, coins and conditioning images. The first binary product on B0 bits has known multiplier given B0, and vanishes on the shorter strip. All other binary products use addresses below four. This explains both dimension bounds. For the actual comparison observe all ordinary and binary products in order as in [the earlier exposure](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). Rank failure of the ten outputs gives an active a. Restrict to its strip. No other target contributes and a pattern for the strip belongs to a list of size at most
$$
                  N(d)=q^{128}16^d+2q^{64}256^d.
$$
The full d is allowed even for one active factor. Construct the list on the smaller conditioning just described, before the mask of row r or the anchor image is used.

At fixed tape two distinct masks with passing responses and two list hits determine the h anchor slots by the [two-mask divisibility calculation](../response/response.md#a-list-and-two-masks). Their common offset may itself depend on the anchor. The probability of such a pair is at most
$$
             N(d)^2\,8^{256(88-8h)}q^{-2048}.
$$
This is below $2^{-4100}$ and $2^{-2050}$ on the two strips respectively. Adding the coincident-mask term by the same second moment argument gives $2^{-129}+2^{-130}$ per output choice. On the remaining full affine fibers the ten outputs are uniform together. This costs 40 list tests and four auxiliary tests.

## Block 15

By [middle activity](../fifteen/argument.md#root-conditions-that-suffice), except on raw mass at most $2^{-128}$ on a pass, at least one of rows 1 through 3 of $S_1$ contains a short unit. The T0 repair leaves its product free. In the [five-product rank test](../fifteen/argument.md#rank-test) the interior gain is therefore $h\ge2$ summed over both signs. The total gain t has $0\le t-h\le4$. The rank losses $r_{64}$ and $r_{640}$ there are both zero by tail span.

Both readouts in that argument have atom bound at most $q^{-1024e'}$ given $T_0$, with $e'=h+\lceil(t-h)/2\rceil$. Indeed the longer one contains the shorter. Now $t+14\le8e'$. In particular the short choice for output zero suffices. Use the longer readout on the other nine. The two [list bounds](../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list) each cost below $2^{-2100}$ with $C=6646$ and no binary guesses. This is a ten-output comparison.

## Block 29

We strengthen the [unused-column rank test](../partialrank/rows.md#rank-tests) in the [quotient argument](../quotientmix/rank.md). The latter keeps free the 255 high coefficients of the last ordinary B1 product, subject to linear restrictions. The extra unused rank permits the comparison for all 128 output coefficients at once.

Apply the [density and digit count](../partialrank/rows.md#local-density-and-digit-count) before T0. The 43 pure rows 66–108 of $S_1$ use disjoint raw images on the indicated columns. The first test below also uses the T0 part of row 65, disjoint on those columns. For each field, pivot slots in a span of dimension w cost at most $24w$ bits per group of 256 words. A specified row costs at least b bits per group, where b is 24 per complete slot less one per top layer. Unknown T0 dependencies cost one factor $2^{32768\Delta}$ per event. The independent centered-word grid itself costs less than two.

* On $[16,256)$ take $b=5585$. Apply the [common deletion proof](../quotientmix/rank.md#one-deletion-works-in-both-factors) to rows 82–108 modulo rows 0–81. If no deletion of one common row works, two rows each lie in the span of the other 107, omitting both selected rows, possibly in different signs. The mass is at most $2808\cdot 2^{32768\Delta-512(5585-24\cdot107)}<2^{-4596}$.
* On $[224,256)$ take $b=744$. A rank at most 20 in either sign implies that 20 rows span the remaining 23 there. The mass is at most $4\binom{43}{23}2^{32768\Delta-23\cdot256(744-24\cdot20)}<2^{-14290}$. Thus this restriction removes at least 21 dimensions of the T1 observation span in **each** sign.

Use one common auxiliary B0 test, or reuse one of the four already chosen. Observe $T_0$, the eight ordinary B0 products and $T_1[0,82)$. By the first test the 26 retained late products are now jointly uniform. The choice of the deleted row uses $T_0$ alone. Neither A0 nor D0 nor the binary observations have been conditioned upon.

For each $a=0,\ldots,9$ take the [restricted addresses](../quotientmix/rank.md#what-can-be-known-before-testing-the-rank) in $[16,216)$, omitting the target entries $64a+[0,53)$, the eight entries of the deleted row and
$$
           [129,141)\ \cup\ [151,153)\ \cup\ [184,195).
$$
These 25 columns contain the unknown part of $S_1[109]$. Also allow variation on $[224,256)$ for $a<3$. Extend by the same B0 and T0 repairs. The extra scalar maps in [the restriction table](../quotientmix/rank.md#observations-on-the-restricted-space) are known at this earlier stage and total
$$
             P=2047+511+255+2047+511+3\cdot511=6904.
$$
This includes the actual unreduced A0 change, the ordinary D0 and A1 and D1 maps, the first B0-bit product and the first three B1 products. The remaining T1 span is invariant under simultaneous big rotation. After requiring zero on the extra unused entries its dimension per sign is at most $w=110-21=89$ for $a<3$, and at most 110 otherwise.

| Output | Minimum retained entries | w | Minimum difference |
|---|---:|---:|---:|
| 0 | 130 | 89 | 41 |
| 1 | 114 | 89 | 25 |
| 2 | 128 | 89 | 39 |
| 3 | 146 | 110 | 36 |
| 4–9 | 167 | 110 | 57 |

The last six rows follow directly because the held output addresses then lie above all 256 T1 addresses, and both repairs miss them. Each calculation fixes just its own target entries. For a dual of Hankel rank r the [eight-slice projection](../quotientmix/rank.md#how-much-of-a-hankel-pullback-can-fit) therefore forces at least $8\cdot25r-P$ independent digit equations. The ten tests for any rank above 37 have total exceptional mass at most
$$
        20\sum_{r=38}^{256} q^{2r}16^{P-8\cdot25r}<2^{-347}.
$$
We used the same finite Hankel count as the cited proof. At rank 38 the base-two saving is 352 before the external factor. Only now expose the other observations and the reduction of the last B1 product in [the specified order](../quotientmix/mixing.md#the-remaining-affine-space).

In that argument put $R=37$ and use the identity on $R_{128}$ for the target projection. The leakage frequencies lie in a common set of size at most $q^{2R}$, with at most $q^R$ on any one affine fiber by [the linear family bound](../quotientmix/mixing.md#a-linear-family-of-low-rank-sequences). For any two distinct high vectors some packed slice differs by a unit. Under the original marginal of the setup entry at $64a+25$ the difference is uniform on the **whole** $R_{128}$. Thus the squared Fourier mean for each fixed nonzero target character and each fixed leakage frequency is $q^{-255}$. The [adaptive estimate](../quotientmix/mixing.md#averaging-after-the-leakage-is-chosen) gives
$$
  \mathbb E[1_{\rm good}\operatorname{TV}(\nu,\mathcal U_{128})]
       \le \tfrac12\sqrt{q^{128+3R-255}}
       = \tfrac12 q^{-8}<2^{-256}
$$
per target. The expectation uses the original setup mass. It permits the realized subspace and coset to depend on that same setup entry.

Use [overlap weights](../quotientmix/mixing.md#charging-a-distance-without-changing-a-price) on the ten whole outputs, multiplying them on the common good set. Discarded mass is at most the sum of the ten losses. This is a measure comparison in the proof. No acceptance step changes. The weights depend only on the prefix before an L2 proposal.

## Cost and verification

With one additional auxiliary test allowed, the total after the [selection transfer](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) is bounded by
$$
\frac{251}{250}\left(
24\cdot2^{-19450}+5\cdot2^{-382}
+40(2^{-129}+2^{-130})+2^{-128}+2\cdot2^{-2100}
+2^{-4596}+2^{-14290}+2^{-347}+10\cdot2^{-256}
\right)<2^{-123}.
$$

Of the 124 remaining positions in [the joint charge](../interiors/price.md), 54 use rows chosen by the root in the eight earlier response blocks. The other 70 occupy blocks 6–9, 14, 15 and 29. The 36 window assignments may depend on $T_0$, which is fixed before their local comparisons. The full group laws above allow these projections. With these comparisons in place of the earlier tests one can bound the group charges on the common submeasure, using the structural zero convention in [the reference calculation](../general/README.md#reducing-the-degree-of-the-test) and paying the lost mass once for a target bounded by one. This gives no assertion that every earlier sufficient test passes. The response cost and the parameter range outside the stated hypotheses require separate bounds.

Use Python 3.10 or later with NumPy and Lean 4.36.0 with Mathlib for the [full replay](README.md#replay).

~~~sh
bash check.sh
~~~

[The calculation](compare.py) prices both strips, all ranks in the five-product proof and all placements of the omitted image. [Its log](compare.log) records the integer margins. [The independent replay](replay.py) constructs the physical rows in forward order, enumerates the strips by response plane, recomputes the costs, and checks the vector-output adaptive comparison on a small field with a nonlinear injective code. [The replay log](replay.log) gives the checks. The affine and probabilistic arguments are written proofs.
