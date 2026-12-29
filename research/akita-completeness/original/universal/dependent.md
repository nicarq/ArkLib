# Keeping X₂ with redundant fixed rows

Keep the conclusion, root tests and notation of [retain.md](retain.md), with its same 2⁻¹⁵⁷ bound. The first 65 rows can have dependencies on either or both ring factors. Use the structural zero convention of [grouped.md](grouped.md) also for rows 16 through 22. Their known zeros are retained with no rank increment. The following sufficient conditions are checked on the original fixed multipliers and early point. They involve no values of T₀ or T₁.

## Tests on the fixed rows

Include all 65 rows in F. Use p for the larger of the two ranks on the CRT signs. Let Z contain the identically zero rows and J the rows whose removal lowers the rank by one on **both** signs. Thus J consists of the products that are free given all other fixed products. All of J are jointly free by linear algebra. The remaining rows may have arbitrary linear dependencies. These sets are obtained from the two row reductions, for example by finding the union of supports of bases of the two left kernels and taking its complement for J.

1. Require the restriction of F to the same 65 slots B of retain.py to have its full image. Compare ranks on each sign. Require the same opening test as in retain.md, namely surjectivity of the nonzero opening products of rows 12,13 on the kernel of F on [32,256). Neither test requires that the dimension of the image of F equal 65 on either sign.
2. Use profile(p,J,Z) in [dependent.py](dependent.py). For each nonzero B₁ slice starting at a, take the free products at indices t=a+4,…,a+26 with t≥5, meaning indices in J or at least 65. Require eight times their number to be at least p+66. Skip a slice only if all its products are structural zeros. For each nonstructural row 16 through 22, require the eight-position test raw(r,b,J) on each low band b. This is precisely the raw geometry of retain.py restricted to products in J. In particular its other rows need not be free. A row r here is structural if all nine indices starting at 4+8(r−16) are in Z. The test requires no donor for such a row. No raw test on row 15 is needed.

The profile check is finite even for dependent rows since each band has at most 64 candidate positions. The checker includes examples of index patterns accepted by this sufficient test. These examples verify the combinatorial test only.

## Earlier comparisons

All restrictions by the 65 ring rows now cost at most p ring equations. Take bases separately over both signs and pad with zeros before combining by CRT. Because B supplies their full image, all prefix corrections of retain.md work on the actual attainable values. Apply [free.md](free.md) to J with the same change of 65 or m to p in the rank costs. The fixed reading law at the first 32 slots and D₀ follows from the exterior D₀ correction and the full image on B. All of J, all 45 later products, A₁, D₁ and all nonzero B₁ readings have the stated joint replacement. Indeed the only changed part of that proof after the fixed-row comparison is the final Hankel test. The prescribed windows now leave at least p+66−(p+45)=21 slots there instead of 18, even if there are more than p nonzero fixed rows. A completely zero slice has no dual to count. In all later uses the nonfree fixed values are kept on their actual marginal. They can be generated from the original setup prefix and then that prefix forgotten. This marginal and the retained first 32 slots are independent of T₀ after the root substitution.

## Moving row 15 to the opening step

In groups 1 and 6 row 15 occurs on two low bands. These groups have no other low opening row. Treat its two readings as opening products throughout the proof. The last 576 cells use just the fixed products 0 through 4, not necessarily uniform. In particular they remain fixed in the opening comparison. All other groups use the original opening argument.

On [4,256) impose F and the two first Y compression maps, at their actual multipliers. These two degree-128 formal maps have at most 510 scalar components. D₀ is corrected externally. The D₁ surjectivity step still works on [32,256), where the compression maps give zero. Now add the row-15 products. Use the 19 local slots in [4,26) whose offsets are absent from B modulo 64. Vary them in a chosen band with nonzero dual, correcting F on B, with their copies frozen on the other bands. The affected opening digits are from rows 98 through 108. Their D₁ copies are on band 3. Use the same interior opening comparison as for row 14 of retain.md. Keep all other opening digits and the actual fixed products. The compression multipliers are fixed in this count by the earlier B₀ and B₁ comparisons. This is a use of the comparisons for the failure probability only, before conditioning on passage or the values under test. The other row-15 reading costs 128 dimensions. Outside band 3 one may charge D₁ another 511 dimensions. On band 3 include the D₁ dual in the count and use the mixed rank 52 of [opening.md](../rank/opening.md) on eight planes per slot. The smaller guaranteed surplus is at least

    4(19·8·52−510−128) − 32(511+128) > 2000.

Thus these products can be imposed with D₁ while preserving F and the compression maps. No surjectivity of the compression maps is required.

Add T₁ and A₁ next using [32,256), where the two compression maps are automatically preserved. For each variable row 96,…,109 additionally omit local slots 2(t−96),2(t−96)+1 on all four bands. This removes the affected opening of that row. The independent actual root quotient is used as in retain.md. The non-anchor windows retain at least 24 slots after ring costs, which still gives over 12000 bits before constants. The anchor 66 is unchanged. Finish by adding the nonzero B₁ slices jointly on [32,256). In the windows of test 2 the fresh products avoid 0 through 4, so none of their digits occurs in the new row-15 multipliers. The three rank arguments together show that the opening products remain free after imposing the final readings.

For the B₁ test, impose the p+45 reduced equations and at most 5629 scalar constraints as in retain.md. The chosen slice has n≥p+66 positions. Thus at largest individual Hankel rank r the bound is

    8·21r − floor(5629r/128)      for r<64,
    8·21r − 5629                  otherwise.

The paired rotation argument of row29.md applies without change. Four bits per pivot and 4⁴q^(8r) tuples give price below 2⁻²¹⁹ over all seven groups, including the grid density. This replaces the smaller late B₁ term of retain.md.

## Remaining low products

For each response call in groups 1 and 6 use the same eight positions W as retain.py. Replace the seven donor rows by the first seven t in 66,…,95 for which both D₁ addresses 2t and 2t+1 miss W and B. Freeze these pairs instead of [192,206). The checker verifies that the correction set still has size at least 175 and contains B as well as 18 other positions on each required side. Thus row 15 sees none of the varied openings. Its early raw products remain fixed and the other low responses miss the changed positions. The groups have at most twelve low response and opening products after including row 15. The original 7200-bit calculation still applies.

The raw step now starts at row 16. Every chosen digit comes from J or a late free product, with its B₁ setup address frozen. The grid comparison may retain all the fixed products outside J. Even an adjacent raw row reading the other half of the same free product uses disjoint grid digits. In particular the raw part of row 15 is unaffected by the variations of row 16. Every remaining estimate and the high-band argument of retain.md apply, omitting structural occurrences. Charging ten interior opening exceptions at 2·2⁻¹⁷⁸ apiece instead of eight, and the 2⁻²¹⁹ allowance above, still gives a joint exception below 2⁻¹⁵⁷.
