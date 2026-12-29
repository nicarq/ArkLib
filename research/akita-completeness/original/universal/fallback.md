# A pre-mask class with no middle test

Use any input and ordinary query on the fresh stock law in original/universal/outputlaw.md. This pointwise certificate needs only pre-mask data and the low-digit estimate. It can be combined by disjunction with the sufficient criterion of original/universal/spectralbase.md. The remaining inputs are open. No probability bound on these pre-mask conditions is assumed.

At physical column j let eⱼ be the actual packed energy of all T₂ images plus the binary allowance of 224 on 80≤j<272, plus a pre-mask ceiling for the high pair sent there. This is available before drawing L2 masks. The ceiling can use the tilegram singleton of original/universal/tilegram.md under its already charged exception. A deterministic choice for the high contribution is to sum, over the two cells at p=171(j−2) mod 512 and p+512, 224 times the largest squared high digit of any admitted integer z with |z| bounded by the sum over rows of their 31 largest absolute values in the cell. Use zero for a zero cell.

Let oⱼ=14336 for j<240 when the corresponding X₂ row can be nonzero and zero otherwise. A zero row has zero opening. Write wⱼ=60 if j<240, 25 otherwise. For any nonnegative integer rate a and any low price limit d the following is a sufficient pre-mask budget to remove the middle test on that history.

    a d / 100 + (1/512) Σⱼ max_{0≤l≤28672}
        [ U(eⱼ+oⱼ+28672+l) − a wⱼ(l−9632)₊²/(100·10⁹) ] ≤ .975.

Here U is the unconditional table of original/l3/review.md with upward rounding to the next multiple of fifty and constant continuation. The maximum is over integers. On the event P(D′−9632)≤d, put l=D′ⱼ and cap the actual middle pair by 28672. Summing the pointwise inequalities restores at most a d/100. Thus the true rejection is at most .975. The rate can depend on the pre-mask history. No extra probability bound is needed for this choice.

If eⱼ≤e throughout, it suffices that at most n of the 240 opening columns have a potentially nonzero opening. These integer certificates use the full and 5+4 limits in original/universal/centeredlow.md.

| e | n at d=.234740 | a | n at d=.306475 | a |
|---|---:|---:|---:|---:|
| 2224 | 240 | 93 | 240 | 78 |
| 3224 | 211 | 97 | 193 | 84 |
| 4256 | 169 | 98 | 153 | 85 |
| 5224 | 136 | 104 | 121 | 97 |
| 6224 | 107 | 113 | 95 | 95 |
| 7224 | 83 | 115 | 72 | 102 |
| 8224 | 62 | 123 | 53 | 102 |
| 9224 | 45 | 118 | 36 | 110 |
| 10224 | 29 | 127 | 22 | 110 |
| 11224 | 16 | 122 | 10 | 108 |
| 12224 | 4 | 125 | 0 | 103 |

The proof uses the first n prices with opening cap 14336 and the next 240−n with zero, since both use the same coefficient. All others use zero. Run `python3 -B fallback.py` in this directory. The example of reach.md passes the 4256 line even under the second low limit. The direct calculation in reach.md also avoids the low exclusion on the explicit lower-bound event there.

A deterministic refinement applies without any low coverage counts. For a cell p gather the thirty rows xᵣ at that cell and set

    g = gcd{2xᵣᵢ, xᵣᵢ − xᵣ₀ : all r,i},
    b = 31 Σᵣ xᵣ₀.

Every signed selected entry from row r equals xᵣ₀ modulo g, including the negacyclic wrap. Thus the integer output is b modulo g. At g=0 all entries vanish. Intersect the preceding absolute bound and admission interval with this arithmetic progression, and bound each digit square by its maximum on that set. Sum the two cell caps with multiplier 224 at the separately prescribed physical addresses of each plane. These deterministic bounds may restrict l in the displayed rule and replace 28672 for the middle. Taking a=0 then removes all dependence on low statistics.
