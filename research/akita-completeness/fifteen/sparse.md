# Pricing block 15 when the early image is already determined by the root images

Use the [same exposure order and notation](argument.md#exposing-just-the-data-needed-by-this-block). A rank test based on the additional dimension of the first five T1 products can fail even for the simple input $M_{i,0}=1$ with all other entries zero. A root mask has coefficients of magnitude at most two. Only its first base-eight digit is needed, so $T_1[0]$ is a multiple of $T_0[i]$ and the other four products vanish. We use the marginal uniformity of $T_1[0]$ **before** conditioning on all of $T_0$.

## A direct test using unused entries

Write $I$ and $A$ for the active rows and active columns of the digit matrix $M$. Require an active column $k\le41$. Its six response slots fall within $S_1[0]$. For a passing L0 proposal, except on the [mask exception](argument.md#root-conditions-that-suffice), this row has a nonzero short entry and therefore a unit in $R_{2048}$. With the masks fixed, $T_1[0]$ is uniform on the big ring before setup observations, even when it is a deterministic function of $T_0$.

The eight big offsets of $T_1[0]$ in output row $a$ have physical addresses $H_a=\{64a+28,\ldots,64a+35\}$. Use the following sets of possible earlier reads.
$$
\begin{aligned}
 P(k)&=\{j\bmod256:6k\le j<6k+6,\ j<1280\},\\
 B(i)&=\{11(i\bmod128),\ldots,11(i\bmod128)+10\},\\
 D(i)&=\{\lfloor(11i+j)/8\rfloor:0\le j<11\},\\
 W&=\{0,\ldots,31\}\cup A\cup\bigcup_{k\in A}P(k)
       \cup\bigcup_{i\in I}(B(i)\cup D(i)).
\end{aligned}
$$
Indeed, $A$ covers the root products and the ordinary response relation, while $P(k)$ covers positions in the first five S1 rows. Each T0 entry becomes 88 pieces of width 256. The eight B0 products share the same tape, each with a local index modulo 128. Each nonzero E0 entry becomes eleven such pieces in D0, with eight pieces per big entry. A zero row gives zero T0 and E0, so the corresponding setup multiplier vanishes. The first 32 entries cover both chains. See [the geometry in the reconstruction](../moving/points.hpp#L6), [the product order](../reference/profiles.cpp#L55) and [controls](controls.py).

If each $H_a\setminus W$ is nonempty, choose one address in each by a fixed rule. Changing any of those ten big entries leaves every observation fixed. Each chosen address corresponds to a particular 256-word slice of $T_1[0]$. Such a slice is all zero with marginal probability $q^{-256}$. Charge at most $10q^{-256}$ for a vanishing slice before revealing the observations. Several choices can use the same slice.

On the remaining fibers, each selected group contains at least one nonzero small multiplier because the digit encoding and packing are injective. The multiplier is a unit in both small factors by shortness. Varying the corresponding setup subentry produces every increment of that row and leaves the others unchanged. The ten directions sum to a joint lift, as in [simultaneousLift](Suffix.lean). This works for any number of active root rows satisfying this support test. For example it covers the two stored one-band inputs with active column zero and rows $\{802\}$ or $\{11,58,104,151,197,244,337,663\}$.

## All placements of a single active row under a column restriction

Define
$$
 H^*=\left(\bigcup_{a=0}^9 H_a\right)\setminus\{0,\ldots,31\},
 \qquad A^*=\{k<2560:(\{k\}\cup P(k))\cap H^*=\varnothing\}.
$$
Suppose there is **one nonzero row** $i$ in $M$, $A\subseteq A^*$ and $A$ contains at least one index $\le41$. There are 2,448 allowed columns and 31 possible early indices. The first five columns all qualify. Any admitted values on those columns are allowed. This is a statement about the digit matrix, with no distribution on the support. For one active row a nonzero root digit times a nonzero mask is a unit, so the initial activity is even deterministic on passing proposals.

The [placement enumeration](controls.log) checks every $i$ from 0 to 1023 and every output row $a$. For 991 values of $i$ the direct test succeeds on all ten rows. In each of the remaining 33 placements exactly one output row is blocked. It has $a>0$. The other nine rows have the free directions from the previous section. Thus a nonzero functional witnessing failure of joint surjectivity must vanish on those nine output rows, outside the vanishing-slice event. The counts are a partition of the possible placements. They give no probability weight to placements.

In the blocked row retain the consecutive addresses $J_a=H_a\setminus D(i)$. Write $b=11(i\bmod128)$. All these addresses belong to $B(i)$. Project a bad pullback to $J_a$. There is no contribution there from any T0 or early T1 product, the response relation, D0 or the binary chains. Only one ordinary B0 product has a possibly nonzero projection. Its projected multiplier depends only on the chunks of 256 words in $T_0[i]$ whose indices belong to
$$
 K_a=\{\lfloor(8(j-b)+s)/11\rfloor:j\in J_a,\ 0\le s<8\}.
$$
Every element of $K_a$ is between 0 and 7. The projected space has dimension at most 511. No need arises to condition on the entire B0 value or on the other chunks of $T_0[i]$ in constructing this list.

| Number of placements | Blocked output row | Number of retained addresses | Number of T0 chunks |
|---:|---|---:|---:|
| 16 | 2 or 8 | 8 | 7 |
| 16 | 3 or 7 | 8 | 6 |
| 1 | 9 | 7 | 6 |

In the last case $i=439$. Its D0 product touches addresses 603 and 604, and $H_9$ runs from 604 through 611. Removing 604 leaves 605–611. The B0 product there uses six chunks. Retaining all eight addresses while omitting the D0 observation would be invalid.

The raw projection of $T_1[0]$ has rank $256|J_a|$ on the unconditioned tape since the whole product is uniform. Conditioning on the chunks in $K_a$ costs at most $256|K_a|$ in rank, even with full dependence between the images. Therefore the remaining dimension is at least 256. See [afterReadout and chunkGap](Suffix.lean). The latter inequality uses the fact that seven or eight consecutive groups of eight pieces touch strictly fewer chunks of eleven pieces.

Apply the [two alphabet counts](argument.md#why-a-bad-pullback-forces-a-short-list) to the projected space. It has no required shift invariance, so allow all 511 dimensions in either count. Conditional on the partial T0 readout the probability of a bad projected pullback is at most
$$
 q^{-256}\left(q^{128}16^{511}+2q^{64}256^{511}\right)<2^{-2051}.
$$
This event contains the blocked-row obstruction even when the full observations use the missing T0 chunks. The [arithmetic](bounds.py) allows ten times this charge in addition to the free-row vanishing slices. The calculation thus covers all placements in the specified support class. In particular, an arbitrary polynomial in the first root position of any single row is permitted.

## Other early rows and multiple active root rows

Choose one $r$ from 0 through 3 before seeing any setup or masks. Require a fixed active $k$ with $256r\le6k\le6k+5<256(r+1)$. Use $T_1[r]$ throughout in place of $T_1[0]$. This shifts all $H_a$ by $8r$ and changes no other forbidden address. The same mask argument gives a nonzero short row, so the same unconditional uniformity and projected list proof apply. In particular the exclusion $P(k)$ still refers to **all five** observed products.

For a single active root row, define $A^*_r$ as above with the shifted strips. [Enumeration](controls.py) gives the following counts. A possible early index must also belong to $A^*_r$. The support restriction must hold in full for one chosen $r$. Combining allowed columns from different rows could invalidate a certificate.

| $r$ | Allowed columns | Possible early indices | Placements with ten free rows | Placements using one B0 list |
|---:|---:|---:|---:|---:|
| 0 | 2,448 | 31 | 991 | 33 |
| 1 | 2,446 | 33 | 992 | 32 |
| 2 | 2,446 | 28 | 1,000 | 24 |
| 3 | 2,443 | 34 | 992 | 32 |

For multiple active root rows, use the following sufficient condition for each output row $a$. First remove from its shifted strip the first 32 entries, $A$, all $P(k)$ for active $k$, and all $D(i)$ for active $i$. On the remaining addresses, mark each $j$ with the set of active $i$ such that $j\in B(i)$.

* An empty mark supplies the earlier free direction.
* Alternatively, take an active $i$ and a set $J_a$ with every mark exactly $\{i\}$. Require more addresses in $J_a$ than distinct chunks in $K_a$, defined using this $i$. The same projected space costs at most 511 scalars. No other B0 multiplier contributes there. The rank loss from partially observing this one $T_0[i]$ is at most $256|K_a|$.

Require one of these conditions on each row. A nonzero functional has a nonzero coordinate somewhere. The other nine rows contribute nothing to that row's projection. Thus the same ten-term union bound applies even if different rows use different partial observations. No joint conditioning on those partial readouts is used. The [checker](controls.py) uses all addresses with the chosen singleton mark, a sufficient choice.

There is an additional simplification when the same strip is read by several products. Merge root rows in a mark only if they have **equal digit rows in $M$ and equal indices modulo 128**. This criterion is determined by the root. Equality in $M$ gives equality of their complete T0 products, including the exact balanced digit encodings. Equality modulo 128 places these multipliers at the same setup offsets. On a set $J_a$ marked by just this one class, every affected B0 product therefore restricts to the same linear map on the projected addresses. The span of the projected functionals of all those products still has dimension at most 511. One representative's chunks suffice. The other products can differ away from the projection. The D0 exclusion still uses every original active row.

For example active root rows 14, 20, 43 and 49 with column zero give six free rows and four list comparisons. The control with rows 14 and 142 and a single unit scalar in column zero in each row passes after merging. Replacing the second scalar with two defeats that particular test because equality of the digit rows has been lost. This failure says nothing about the actual energy. The checker takes the row identities as input. A caller must justify equality from the full digit rows, including every coefficient. These tests require neither an independent redraw of a setup address nor a change in the transmitted proof.
