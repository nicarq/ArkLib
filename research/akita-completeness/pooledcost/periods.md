# A wider sufficient test on fixed digit rows

Keep the periods, signed-copy cases, ordinary queries, schedule and fixed ideal law from fourth.md. Choose any allowed period p of the nonzero digit row with columns $P_j$ indexed modulo p. Signs are those of admissible signed copies of that row. Write $k$ for the largest power of two dividing p. The following condition is sufficient for **three-template prices**.

* The row does not have period k, or
* some coefficient of $\sum_{0\le j<p} P_j$ is not divisible by 63.

In particular the first alternative holds for every least digit period in the list having an odd factor larger than one. If testing a shortened row, use a genuinely available period and its own image comparisons.

In addition, apply any one of the opening conditions in the table. The bounds are upper bounds on $10^9\mathbb E[1_{R_2}D]$ of pooledcost/law.md. The column headings count the split comparisons in block 29 of splitprice/README.md.

| Opening test | 0, unsigned periods through 32 | 1, unsigned 36 or 40 | 4, signed period-16 family |
|---|---:|---:|---:|
| Both lanes equal $dJ$ for some $d\ne0$ | 46,647 | 47,436 | 49,380 |
| Both lanes equal U with an odd coefficient | 82,910 | 84,077 | 87,120 |
| Both-lane projection onto fixed parities | 29,994 | 30,610 | 32,049 |
| Unit in the span | 97,324 | 98,641 | 102,121 |

The first three tests need one column j and one lane pair $h,h+16$ as in fiveactive/sources.md, $0\le h<16$. Write $J=1+\cdots+Y^{63}$. The third test is exactly the 'Both' case of fewlanes/sources.md at $j,h$, requiring $M(H)\supseteq2G^n$ on the four-indices-per-group joint projections of both lanes for one through four groups. The fourth is oneextension/README.md § The span condition. A nonzero lane with zero mate suffices. Multiple conditions may hold and one may take the smallest price. None of the first three conditions needs a small second column. The $2^{30}$-entry constant input follows separately from constant.md even without applying these checks.

[The cyclic calculation](orbit.md) proves the template condition, including the separate order-five difference argument. This condition applies before using any of the four opening tests.

## Opening and original response prices

For the first row of the table, a single usable pair supplies all three selected digit rows of constant.md in a full period. Other columns and lanes can be arbitrary. Use that proof verbatim from its augmentation step. The earlier mask sum R uses the row signs absorbed into its signs. The signed image and T1 comparisons have the timing required at fixed L0 masks.

For the next two rows use the same augmentation on two successive low digits instead. For the second row take the identified twin maps. The fixed-parity comparison of fewlanes/projection.md holds for every U with an odd coefficient. For the third row take the two separate input lanes and use the prescribed joint projection. In each case the earlier rational two-digit incidence argument in fewlanes/moments.md applies directly to the added tests. The prior small-column hypothesis was needed to obtain homogeneous tests, noninvariance, and zero constant columns. Augmentation, the cyclic calculation and the twoextension/opening.md constant-column proof supply these without that extra column. The price calculation uses the corresponding fixed-parity entries 82,909 and 29,993 in fewlanes/replay.log, plus a conservative one ppb for the changed point comparison. The new sum is less than one ppb at the original caps regardless of lane case. The unit-in-the-span row uses the three-template general-support price already computed in oneextension/prices_one.log.

Finally apply the original three-template general-support split allowances of splitprice/README.md. For one split use $\lceil1.010414R\rceil+303$ and for four use $\lceil1.040720R\rceil+833$. These factors apply to the original response price R. They do not alter the proof or any nonce limit. Only the table's last entry exceeds the 100,309 ppb allowance if that amount were assigned entirely to D. The other image costs in residualrank/response.md remain separate.
