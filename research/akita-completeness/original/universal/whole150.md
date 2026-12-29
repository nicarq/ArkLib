# The 150 products in 21 groups from local native ranks alone

This comparison needs **no projection, lift or independence between windows**. It applies in particular to every full native rank layout, including arbitrary matrices that determine all the relevant setup slots upon observing T₀. Fix the input, ordinary query, returned root mask and L1 point. As in [grouped.md](grouped.md), the addressed rows have pre-passage formulae, so later stopping indicators are discarded for nonnegative tests.

For each r=23,…,28 let Gᵣ contain all native indices touching the X₁ rows that supply the T₁ products in X₂ row r. The sizes are at most 82 at r=23 and 211 otherwise. Use the full tape. Suppose the sum of the two big sign deficiencies from row rank |Gᵣ| is at most one **for each of these six sets separately**. Then for X₂ sources 12,13 and 16 through 28, all nonstructural T₂ readings admit independent uniform upper comparisons within the groups below. The common discard is below **2⁻⁶⁹⁰**. All zeros from grouped.md are kept as zeros. There are at most 21 groups, depending only on the input. Run [wholedef.py](wholedef.py). When all six deficiencies vanish, one may use the alternative constants below for a charge below **2⁻³⁹⁶⁰** by [whole150.py](whole150.py).

## Partition and earlier rows

Each product (r,b) belongs to tile (30+10r+b) mod 64. Keep whole tiles. The 60 occurrences with 23≤r≤28 use 60 distinct tiles. The other four, numbered 0 through 3, form one group. For each of the six rows take the following groups of bands.

* Put 0 through 3 together, including 8 and 9 also when r<28.
* For 4 through 7 use two groups as specified below. For row 23 use any two pairs.
* For r=28 take 8 and 9 separately as singletons.

In each group call all accompanying readings of rows 12,13,16,…,22 the earlier products. Each band sees at most one earlier raw row and at most one fixed opening row. All earlier raw products in bands 0 through 3 use a single row, if any. Therefore the proof of grouped.md applies without change, using only the bands present. Its price is below 2⁻¹⁸⁰⁰⁰ per group. The four leftover tiles have just raw row 16 on bands 2 through 5 and raw row 22 on bands 6 through 9, so satisfy the same condition. It remains to release the one late row of each other group while retaining its earlier products.

## Two ways to release a late row

Write T=T₀[Gᵣ], P for the first 256 big setup positions, and E for the set of indices of the fixed T₁ products supplying the earlier raw rows in the group. Observe T and the T₁ readings in E, then all earlier products in the group. For row 23 also observe T₁[60:66] and the contributions of its first 704 cells to the target products as in [raw60.md](raw60.md). Call the remaining donor readings Y, all nine T₁ products of the late row for r≥24, and products 66 through 68 for r=23. At fixed T these are big-ring linear in the tape.

For n target products take a nonzero scalar character on them. Write its varying phase as ⟨V(U),X(Y)⟩ as in [lastdrop.md](lastdrop.md), with any already observed contribution fixed. Compare to the same formula on the same U using independent uniform Y. At the end the independent replacement gives the desired uniforms jointly with the retained data by the one-private-product hash estimate of [diagonal.md](diagonal.md), at cost ≤q^−384. In the comparison it suffices to bound the **mean absolute difference of the two conditional coefficients** by 2^(−4096n−701), since there are at most q^(128n) frequencies. No uniformity on every conditional leaf is required.

**Prefix directions.** Use a subspace of big-ring directions preserving T, all products in E and any preceding boundary products. Crucially, it is **zero on all setup bands of the earlier raw products**. Thus those products are preserved with no dependence on the adaptive multipliers. Charge d scalar conditions for the fixed opening products and any fixed contribution at 23. For 23 in the group containing low bands, charge 128n more equations and take a union over the six values at 60 through 65, costing 6·65536 bits, when specifying the earlier contribution. For 23 in the high pairs use P directions only, so the contribution needs no equation or value union. Suppose before these scalar restrictions and after preceding Y products at least m sign dimensions still project onto P on each sign.

Apply the last-decrease proof of lastdrop.md, intersecting the section with the d scalar constraints before testing V. The arithmetic saving **before** paying native deficiency and output frequencies is

    floor((16((m−1)1024−d)−512m)/3) − 32768 − boundary charge.

The same bound suffices for the ordinary Y tests, including when d destroys ring linearity. The rank tests are counted on the original T marginal, since the earlier raw products have been avoided, and the fixed openings are known independently of T. The rank-deficiency price is at most 32768 bits. The checker gives at least 33500 bits after the 4096n frequency cost and before that deficiency, leaving ≥732. The union over steps, signs, ranks and densities is less than 2²⁹ as in raw60.md.

**High directions.** This second method is only used for r≥24 with all targets high. Suppose there are pure big sign directions outside P preserving T and all earlier products on which V has scalar rank at least a. Every Y is unchanged by them. Thus the actual conditional coefficient vanishes unless X(Y) annihilates that fixed image, in the sense that averaging on the directions first bounds the coefficient by the conditional probability of that event. Average this probability **without** conditioning on the earlier readings. Given T alone the nine Y are uniform outside the ordinary failure of [ten.md](ten.md), because at least 256−211−8=37 prefix sign dimensions remain before each addition. Before the grid and rank-deficiency charges the savings exceed 100000 bits even with a sign-dual union. For the replacement uniform Y is automatic. On either grid the event costs ≤2·2^(−8a) by the paired argument of lastdrop.md. No independence of Y after conditioning on earlier products is used. We will have 8a−4096n≥730.

## Baseline groups and row 23

For the group starting with 0 through 3 all earlier raw bands are high. Use P only, charging d=128 per earlier opening. On rows 24 through 28 take m=256−|Gᵣ|−|E|−8. For row 23 also use P, omitting the two low earlier raw bands in a paired group, so the starting size for such a pair is 128. Besides T and E subtract eight big equations for 60 through 65 and up to two preceding Y products.

## The four high bands of rows 24 through 28

Here the only earlier raw source is r−6 and for late band b its setup band is b−4. Let R be the lesser rank over the big signs of T restricted to the exterior of P. If R≥116 take any two pairs. Omit the two earlier low bands from P and allow corrections in the whole exterior. Even after imposing T at least 128−|Gᵣ|+116 prefix sign positions remain, by lifting through the exterior. Deduct nine earlier big equations and eight preceding donors. This leaves m≥10. At most two fixed opening products need charging.

Otherwise fix a big sign of exterior rank at most 115. Project the pure exterior kernel of T onto the four target bands. Its codimension over that sign field is at most 115. For each offset j=0,…,63 impose zero at preceding offsets in all four bands and take the possible four entries at j. The sum of the codimensions of these local spaces in the four-dimensional big-field space is at most 115 by successive projections. At least seven offsets have codimension at most one. Call them good.

Record the support of the unique local equation at each good offset of codimension one. A full local space records no support. For a character supported on a nonempty set B of bands, at every good offset **except** those recording exactly B the contribution to the V rank is at least 512. Indeed, if an active entry is absent from the local equation it can vary alone. Otherwise the equation has an inactive entry to correct it. On the chosen active band the first eight ordinary cells of a pure big sign are free, and a nonzero small functional sees at least 64 scalar dimensions in each. The contributions add by triangularity because preceding offsets vanish. The setup coordinates outside these four bands do not occur in V.

There is at most one support recorded on a strict majority of good offsets. If it is a singleton isolate that band and group the other three together. If it contains at least two bands split its elements across two pairs. With no majority take any two pairs. Except for the isolated singleton, every nonzero character of a group now gets at least four good offsets of rank 512. The earlier raw products are low and the fixed openings cost at most 128n scalar dimensions. Thus use high directions with a=4·512−128n for n≤3.

## Singletons

For an isolated singleton b and for bands 8 and 9 of row 28, exactly one earlier raw band lies in P and no earlier product uses b. Test the T kernel on b alone. If its dimension on one big sign is at least two, use high directions at a=1024. Indeed two freely projected big entries give two independent 512-dimensional images. Otherwise take directions in P minus the earlier low band, together with b. There are 256 positions. After imposing T and E, projection to P loses at most one further sign dimension since the kernel confined to b has dimension at most one. Use m=256−|Gᵣ|−|E|−1−8, charging fixed openings as before. This includes the extra earlier raw partner of row 28.

For the zero-deficiency variant change the exterior threshold 116 to 110. There are then at least ten good offsets in the second case, giving at least five usable offsets in place of four. The checker verifies margins of at least 4000 in both calculations.

Combine the per-group errors by the minimum of the marginal good-density ratios on the original measure, as in [outerbands.md](outerbands.md). All products used have pre-passage formulae. The result is an upper comparison on the reached measure for nonnegative tests in each group separately.
