# The last block

## Six outputs with a root test

Use the [same experiment](response.md#experiment). Require that all columns from 256 through 639 admit repair on $L$ by base-field column identities, and that the columns from 640 onward span the whole column image in both big CRT factors. Require a nonzero row $i$ of $M$ with $990\le i\le1011$. These are exactly the T0 images whose complete eleven slots lie in $S_1[108]$. The [index checks](layout.log) start at $16768+11i$.

The [assembly code](../moving/history.hpp#L175) places T1 at small offset 15,808. Block 29 begins at 29,696. Its first twelve big slots contain the packed base-16 digits of the following 3,072 raw field words.

| Offsets within the block | T1 words |
|---|---|
| 0 through 3 | Last half of row 108 |
| 4 through 11 | All of row 109 |

Fix independent coins. Expose T0 first. The complete T0 image required above is uniform before this observation. It vanishes with probability $q^{-2048}$. Otherwise $S_1[108]$ contains a nonzero short entry, hence a unit. All of row 108 is fixed by T0 and the coins. Conditional on T0 the first 256 setup entries are jointly uniform because the spanning columns can absorb their changes. Thus the last half $Y$ of $T_1[108]$ is uniform on $F^{1024}$ **at this point**.

To fix the whole block, continue with the [L0 observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block), then all T1 products, the ordinary L1 response relation, B1 and D1, and the two stages of their binary products. The points and masks are fixed and $S_1$ determines the partial openings. Each new observation is affine for fixed earlier values. The source is constant on each resulting fiber.

Test output rows $4,\ldots,9$ jointly. For an active row vary its first four big entries, repaired on $L$. These entries are at least 256. They miss every T1 and L1 product because the L1 response uses 256 entries, each B1 band uses at most $28\cdot8=224$, D1 uses 220 and both binary stages use fewer. Ordinary L0 response changes cancel as in the [strip proof](response.md#which-observations-matter). Only B0 and D0 remain. Their observation space on the variation depends on T0 and the fixed coins alone. Thus failure places the packed digits of $Y$ on the earlier [ordinary product list](response.md#a-list-and-two-masks), before exposing the other observations. These eight planes recover each raw word. The six-row exception before transfer is bounded by
$$
                    q^{-2048}+6N(4599)/q^{1024}<2^{-9999}.
$$

## A conditional extension for the first four outputs

Split the remaining rows into pairs $\{0,1\}$ and $\{2,3\}$. Require repair on $L$ for all 256 early columns as well. The event $G$ below uses additional rank tests on a reached history. Its probability is unresolved. The [296-image calculation](prices.md#the-spanning-class) does not use it.

Fix the independent coins, including the proposals under test. First retain the L0 observations through both binary stages. This fixes $S_1$. Retain T1 rows 0 through 107 and the **reduced** values of D1 and B1 bands 0 through 2. Those four products have known multipliers at this step. This defines the preliminary affine fiber. Let $Y_*$ denote the 3,072 words in the table.

Use both conditions for $G$.

1. The linear part of $Y_*$ on the preliminary fiber has rank at least 3,007 over $F$. The law of $Y_*$ is then uniform on an affine space of at least $q^{3007}$ elements.
2. For each pair omit its two complete 64-entry rows from the first 256 columns of the T1 matrix $S_1$. Also omit addresses 12–15 and 208–223. The remaining 112 or 124 columns must span the full column image of $S_1$ in both big CRT fields. This guarantees a linear way to compensate every T1 change using only those columns. Choose one from $S_1$ before seeing $Y_*$.

Finish the observations as in the six-row proof. For either pair consider a nonzero output functional and choose an active row $a$ in that pair. Vary the first twelve entries of this row, compensate T1 as specified and repair all T0 changes on $L$. The other output in that pair is unchanged. The other pair may change. The target pullback on this variation reads exactly the packed words of $Y_*$. Only its own row contributes.

### Counting the observations without assuming their values independent

On these variations the following upper bounds count **all** ordinary product and binary product observations once, including any reduced values retained in the preliminary fiber. The variations are defined on the original tape. They need not individually preserve every preliminary observation, since those functionals are included in the count.

| Observations | Maximum scalar dimension |
|---|---:|
| Eight B0 products and D0 | $9\cdot511$ |
| Both L0 binary levels | $2(255+127)$ |
| Ordinary L1 response relation | 2,047 |
| Four B1 products and D1 | $5\cdot511$ |
| Both L1 binary levels | $2(255+127)$ |
| Total | 10,729 |

The L0 response quotient has zero change by scalar repair. At L1 the reduced response relation is zero. Since all T1 changes vanish, only the ordinary product with the fixed L1 response changes. Its upper 2,047 coefficients determine the whole change. The multipliers here are fixed by $S_1$ and the masks. The opening consistency term is fixed by points and $S_1$.

For the B1 products, the cut positions are $0,27,55,82,110$ in [the schedule](../law/prefix.hpp#L8). The two still variable T1 rows enter the last band only at addresses 208 through 223. Neither the twelve test slots nor the compensation slots touch these addresses. The L1 binary product on the concatenated B1 bits uses addresses 0 through 15. The unknown fourth reduced value affects just 12 through 15, also untouched. D1 bits are already known. The remaining width-64 stage has two inputs of $128\cdot32$ bits apiece. Enumerate **all** $2^{8192}$ possibilities before testing $Y_*$. The L0 binary multipliers were fixed with the preliminary observations.

These observations need not satisfy the [half-dimension lemma](response.md#half-dimension-for-ordinary-products) after T1 compensation. Use the entire dimension $D=10729$ for both factor cases. The two-pair comparison fails jointly with $G$ on mass at most
$$
    4\cdot 2^{8192}\big(q^{128}16^D+2q^{64}256^D\big)/q^{3007}<2^{-126}
$$
before transfer. The four choices account for the active row within either pair. The [exact check](layout.py) also finds that rank 3,006 would miss this particular bound. The two tuples are used separately. No assertion of joint independence between them is needed.

## Why the rank condition matters

In [the rank-two example](fixture.py), $T_0[i]$ depends on $i\bmod128$ alone. Rows 97 and 108 in $S_1$ differ in starting position by $11\cdot256$ slots, exactly 256 T0 images. Both are inside the T0 region. Thus their multipliers coincide for every tape. In the rank-one example the same calculation applies to rows 75 and 108 with 768 images between them. The prior observations already determine $T_1[108]$, so the conditional rank of $Y_*$ is at most 2,048. The [actual reconstructions](history.log) verify both equalities. A failed sufficient test says nothing about whether the honest prover rejects. For these roots we keep the actual cells in the score.
