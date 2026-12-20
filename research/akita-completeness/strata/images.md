# Comparing all 300 images

Use the [fixed tests](README.md#sufficient-tests-for-a-fixed-table) and [product ranks](products.md). Follow the [one-proposal comparison](../repairclass/comparison.md) for each nonnegative integrand. We obtain one joint comparison of ten elements of $R_{128}$ in each block from 0 through 28, allowing a structural zero group, and ten individual comparisons in block 29. The common selected loss is below $2^{-59}$. Different comparisons can use different affine observations of the same tape. The ranks are tested before imposing extra observations that might affect their probabilities.

## The B0 products

At fixed X, $U_0,\ldots,U_{1407}$ are independent uniform. At address $11h+u$ the eight ordinary B0 products read slot u of the images at $128v+h$ for $0\le v<8$. They read nothing above 1,407. We need to vary the first 640 entries freely **after** fixing B0 and X. All repairs below end by restoring X on the tail. No T2 target address is touched by a repair.

For $k\le64$ put the opposite change at $j+704$ for every varied j below 640. This adds 64 to h, so it preserves all B0 products, including in the signed case. No B0 inverse or distributional hypothesis is needed.

For $k>64$ let $g_h$ be the vector of eight prototype indices at $128v+h$, and partition the eight bands by equality of their indices. Choose the bank $h=59,\ldots,66$ if its endpoint partitions agree and $67,\ldots,74$ otherwise. Its addresses begin at 649 or higher. The following properties follow from the [layout](layout.py).

* All eight partitions in the bank are equal. Call this partition $\pi$. Images in distinct classes and at different bank residues use distinct prototypes.
* Every $g_h$ for $h<59$ is constant on each class of $\pi$.

For $k\le128$ all eight bands at a residue agree and the eight consecutive residues are distinct modulo k. Above 128, the prefix entries in a column of eight bands form one class and each fresh suffix entry forms a singleton. As h increases the partition refines at most once. Labels at different residues are distinct.

Use one output per class. In the [ordinary product calculation](../freeimage/products.md#eight-ordinary-b0-products) there are now at most eight output sequences and still eight residues. A nonzero dual of maximum Hankel rank r has at most $q^{48r}$ choices. In a class of rank r, each of the 640 independent lower planes over the eight residues has at least r digit pivots after fixing the other classes. The grid density is below two. Except on raw mass
$$
             2\sum_{r=1}^{256}q^{48r}8^{-640r}<2^{-383},
$$
the bank therefore maps onto the space L of ordinary B0 tuples constant on the classes of $\pi$. Its linear right inverse uses only the bank images. Every change below 640 contributes a tuple in L because $\lfloor639/11\rfloor=58$. The inverse cancels this change. This proves the required free prefix and uses a single bank event.

We also need the law of B0 before the later measurements. Consider a prototype i absent from the bank such that every $g_h$ containing i is constant on the classes of $\pi$. Fix all images other than $X_i$ on bank success. At fixed tape entries outside the bank but below 1,408, changing $X_i$ can move the ordinary B0 tuple only inside a coset of L. That coset is fixed without $X_i$. The bank entries contribute the uniform measure on L independently. Hence even after revealing B0, $X_i$ remains uniform. This argument allows different cosets for different nonbank tape entries. No uniformity across cosets is required.

## Blocks 6 through 9

Use the [two-mask calculation](../repairclass/comparison.md#blocks-6-through-9). For output a choose the variation strip $64a+[t,64)$, with $t=32$ for $k\le64$, and 4 otherwise. Use an anchor at root index i with
$$
    16768+11i=256r+j,\qquad r<109.
$$
Count $j\le l<\min(j+11,256)$ with $t\le3l-64b\le62$. Each contributes both of the first two response planes. The narrower strip requires at least eight such slots. Blocks 6 through 9 have 24, 28, 24 and 24 possible anchors respectively. Use any one. Its image is marginally uniform, possibly negated. On these variations the two repairs are independent of X and all binary maps disappear.

For the wider strip require at least nine slots and $i\bmod128<59$. Exclude prototypes in any of the following sets.

* The bank.
* Any $g_{\lfloor p/11\rfloor}$ used by an address p on the strip.
* Any $g_h$ not constant on the classes of $\pi$.

The [38,400 tests](layout.log) leave at least twelve choices each. Fix one using the layout alone. Its product remains uniform after fixing the other prototype images and B0 by the coset argument. On the repaired restriction the ordinary A0 and D0 maps depend on the input, independent earlier coins, strip images and bank images. A0's term from T0 does not change. The binary map using the first B0 bits is fixed by the reduction. No other binary product meets the strip or its repairs. These statements concern maps, before their observed values are imposed.

On a final affine fiber, any failure of joint target rank gives an active output a. Its restriction to this strip annihilates the other nine targets. A0 and D0 cost at most $2047+511$ scalar observations, with 255 extra on the wider strip. Thus before observing the anchor or the mask of row r the list has size at most $N(d)=q^{128}16^d+2q^{64}256^d$, including either one or both small factors. Use $(d,h)=(2558,8)$ or $(2813,9)$.

At fixed tape and all other masks, two different hits on passing draws determine the h slots by [two-mask divisibility](../response/response.md#a-list-and-two-masks). The common additive offset can contain further copies of the anchor. The pair mass is bounded by $N(d)^2 8^{256(88-8h)}q^{-2048}$ on the earlier uniform marginal, below $2^{-2077}$ or $2^{-4141}$ respectively. The same-mask diagonal costs $2^{-129}$ times the hit probability. The second moment therefore bounds a hit by $2^{-129}+2^{-130}$. Use 40 such tests. Expose the actual ordinary and binary measurements on their affine fibers only for the final comparison.

## The other 25 joint groups

For blocks 0 through 5, 10 through 14 and 16 through 28 apply [the tail argument](../repairclass/comparison.md#blocks-with-no-nonlinear-suffix). Tail span suffices for these 24 groups, with zero allowed on a zero source. The total loss is at most $24\cdot20q^{64}(33^2/q)^{1024}$.

For block 15 use the [last 32 big entries](../repeatcost/images.md#blocks-0-through-28) on each output row. The first five T1 products are jointly uniform given X and the coins by the early test. The observation on this strip recovers 8,192 independent words. The restricted maps are known before these products are read. Preserve X on the tail. The ordinary A0, B0 and D0 maps and five T1 products cost at most $2047+9\cdot511+5\cdot2048=16886$ scalar observations in all. No binary map meets the strip or the tail. The packed list bound on the joint rank failure is thus $10 q^{128}(33^2)^{16886}q^{-8192}$.

## The first ordinary B1 product in block 29

Use [the first B1 product](../repeatcost/images.md#the-first-compression-product-in-block-29) with its high part at offset 22. Fix X, **then** the ordinary B0 tuple and T1 products 27 through 108. The repaired prefix and [early rank](products.md#from-rank-to-products) give the independent uniform law on T1 products 0 through 26, before digitization. These are exactly the multipliers of the chosen product. The other three B1 products do not use them. We have not used the remaining ordinary L0 observations or T1[109] to get this law.

For a single target a, extend variations on the following addresses by the two repairs above.
$$
 D_a=[16,216)\setminus\big((64a+[0,53))\cup C\big),\qquad
 C=[129,141)\cup[151,153)\cup[184,195).
$$
Also vary on $J=[224,256)$ for $a<3$, empty otherwise. The entire first array of B0 bits is known. Thus only C needs to be discarded for unknown columns of $S_1[109]$, as in the [restriction table](../quotientmix/rank.md#what-can-be-known-before-testing-the-rank). The variation misses both the target and the first 16 big entries.

For the actual affine measurements take the remaining L0 ordinary products and binary chains before T1[109]. After all T1 products take A1, D1 and the three other B1 ordinary products. Before imposing the reduction of the chosen B1 product, count constraints on its whole ordinary product. Apart from the T1 span the maps on the variation have total dimension at most
$$
         P=2047+511+255+2047+511+3\cdot511=6904.
$$
In order these are A0, D0, the first product on the B0 bits, A1, D1 and the other three B1 products. B0 itself is preserved. Both repairs lie above every address used at L1. As in [the first-product proof](../repeatcost/images.md#which-maps-are-known), the A1 term from T1 lies in its span, the remaining A1 multipliers use only known columns and the unknown D1 contribution from row 109 reads only 218 and 219. The other B1 products see T1[109] only on $[216,224)$. Thus **all these restricted maps** are known at the earlier stage where the 27 products are still uniform. Once the chosen reduction is also fixed, the binary chains at L1 use just the reductions and the held first 16 entries.

A pullback from the first product vanishes on J. Where J is present, the second minor removes at least eleven of the at most 110 T1 dimensions per field. The [quotient dimension bound](../quotientmix/rank.md#observations-on-the-restricted-space) still allows P additional scalar dimensions. Write w for the bound on the remaining T1 dimensions in either field.

| a | Size of $D_a$ | w | Difference |
|---|---:|---:|---:|
| 0 | 138 | 99 | 39 |
| 1 | 122 | 99 | 23 |
| 2 | 136 | 99 | 37 |
| 3 | 154 | 110 | 44 |
| 4–9 | 175 | 110 | 65 |

By [the eight-slice proof](../quotientmix/rank.md#how-much-of-a-hankel-pullback-can-fit), a dual of Hankel rank r forces at least $8\cdot23r-P$ independent digit pivots. The digits across the chosen addresses are disjoint. Enlarging the 27 products to the radix-16 grid costs less than two. The count of sequences of rank r is at most $q^{2r}$. Failure at rank 42 or more in any of the ten choices costs at most
$$
            20\sum_{r=42}^{\infty} q^{2r}16^{6904-8\cdot23r}<2^{-603}.
$$

On the remaining fibers use [adaptive mixing](../quotientmix/mixing.md#averaging-after-the-leakage-is-chosen) at rank cutoff 41 on the full output. There are at most $q^{82}$ possible frequencies in the common set and $q^{41}$ per fiber. Two distinct high vectors differ on a packed slice by a short unit. Use the **original marginal** of $U_{64a+22}$ after the pointwise majorization. This gives total lost mass at most $5\sqrt{q^{128+3\cdot41-255}}=5q^{-2}$ for all ten individual comparisons. Use the [overlap weights](../quotientmix/mixing.md#charging-a-distance-without-changing-a-price) to retain a common submeasure. No new independent tape value is supplied on a conditional fiber.

Including the rank and mask exceptions once, [the exact sum](count.log) after multiplying by $251/250$ is below $2^{-61}$, within the $2^{-59}$ allowance.
