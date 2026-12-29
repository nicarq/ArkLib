# Thirteen lists for the 296 products

Use widephase.md on exactly its hypotheses. One can use just thirteen lists with the same 2⁻¹⁷⁶ price and 1.001 digit-grid density. If residue29.md applies, the four remaining products have their own lists at its additional charge, for a total of seventeen. These are separate comparisons on groups, including incomplete tiles where needed for a trace. They are not a joint comparison over the groups.

1. Retain all seven lists of grouped.md.
2. Keep four lists for rows 6,8,15 and the high part of row 29, respectively.
3. Put all 110 products of rows 0 through 5, 7, 9 through 11 and 14 in one list.
4. Put all sixty products of rows 23 through 28 in one list.

Use mergephase.py alongside widephase.py. The new rank costs also use at most 2³⁰ times the 4000-bit worst surplus allowance. The largest group still permits η^(110·128)·1.000000002 <1.001, for η=2³²/q.

## Merging the response products

First project the ten response rows through root observations keeping also the ten row-14 products. Each upper response multiplier is fixed by T,D,G and the restored B₀, preserving the first four setup slots. None of these rows needs the root A₀ quotient. Under the fresh-mask comparison all response formulas on passage are fixed as usual.

On a band with an active tuple select a response r with nonzero dual and restrict directions to slots j in [12,60] where 64r+j is divisible by three. This gives at least sixteen complete low planes at c=(64r+j)/3. As in widephase.md restore T, impose D,G at scalar cost 766 and restore B₀. In addition impose the ten other products on this band, at cost at most 1280 scalar equations. No other band changes. Thus after the two-sign count the target low-plane array lies in a list of size at most

    2^((8/s)(1024sd+766+1280)).

Here s counts only the active signs of this target component. The other components can be arbitrary because their readings were imposed as direction constraints. All equations can be applied on the real affine leaves. For their failure price the values defining the constraints may be held fixed in the following variation.

Use again the 7200-bit comparison on the full grid after native density enlargement. Change native digits in X₁ rows 96 through 102 on these c. Every response in this list at the chosen j sees only X₁[109] positions before 128, from 153 through 183 or from 195 onward, so the only relevant suffix input is the substituted B₀. The other responses use columns at distance at least two from all the varying columns. The selected groups are internal to the varied X₁ rows, so the row-14 openings through X₁[95] do not change. Thus the entire array list depends only on the frozen data and the target dual. Summing the dual cost leaves the surplus checked by mergephase.py. Project the ten response rows at fixed row-14 images, then drop these rank and mask indicators and integrate row 14 by widephase.md. This gives the one-list comparison without retaining any response on the opening comparison.

## Merging the later raw products

Write Y for T₁. Condition on T and the five early products Y[60:65], without requiring the latter to be free. On that earlier marginal Y[65:109] are jointly uniform except for negligible rank failures. Indeed add Y_65 first, using the last 128 positions of the 256-slot prefix with exterior T correction. These are entirely raw native digit positions. Against a dual on s big signs this gives ≥1024s(128−d−5) scalar equations in the raw digits. Then add rows 66 through 108 in order using the whole prefix. The preceding setup equations have cost at most d+5+43 on each sign, giving ≥1024s(256−d−5−43) equations. In pricing each failure fix all digit letters outside the tested X₁ row. Its letters are disjoint positions in the radix-eight stream. The preceding equation multipliers are therefore fixed even on the full set of 256 positions. Counting nonpivot assignments first pays two bits per pivot as in high68.md, including when adjacent letters share a field word. Use the enlargement q^(1024Δ), grid density below two and ≤(3−s)q^(1024s) duals. No conditional digit law is asserted after observing the earlier readings.

Now hold T and Y[60:109]. These fix all six X₂ rows 23 through 28. Project the five last rows keeping row 23 fixed on each band. Start with all 64 big positions, impose the T loss and all 49 module equations for the Y readings. Impose the other five products of this band as at most 640 additional scalar equations. A nonzero dual for a selected row r≥24 gives at least

    1024s(64−d−49)−640

scalar constraints on its packed digits. For this price alone return to the preceding Y marginal. The target row is a full set of radix-16 digits on 16384 words of the 44 independent products and shares no word with any other current row. The partial endpoint products use opposite halves in adjacent rows. Every coefficient in the other conditions is therefore fixed when varying just these words on the grid. In particular the 49 module equations depend on T and fixed data, not the values of Y. Use four bits per pivot and the band dual count. This proves the simultaneous projection at fixed row 23. Finally integrate row 23 by its own widephase.md marginal. All remaining indicators can be dropped only after their required implications.
