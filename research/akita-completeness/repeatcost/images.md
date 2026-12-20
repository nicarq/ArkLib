# Comparing the 300 images for signed repetitions

Use the [fixed hypotheses](README.md#which-fixed-rows-qualify). Take the raw honest proposals with setup-independent coins fixed. As in [the full comparison](../repairclass/comparison.md), the observations can differ for each nonnegative integrand. They are affine on each earlier fiber. Any loss stated before selection is multiplied by at most $251/250$ when passed through L1.

## The repeated templates

For rows 66 through 108 the [S1 multiplier](../moving/history.hpp#L121) at column c is slot u of $\sigma_i x$ where
$$
                256r+c-16768=11i+u,\qquad 0\le u<11 .
$$
Here a slot consists of eight consecutive width-256 digit arrays. At $r+11$ the root label advances by 256, leaving the sign unchanged. Call the eleven rows 66 through 76 the templates.

In both large fields the templates have rank eleven on columns 224 through 234 except on raw mass at most
$$
             22(2(\lceil q/8\rceil+2)/q)^{256}<2^{-507}.
$$
For this statement use x uniform before selection and the [common perturbation](../middlecost/signed.md#a-single-fiber-for-t1-rows-0-through-108). Vary its first 256 words, partitioning each into intervals on which the digits above the lowest of both signs are fixed. There are at most $2(\lceil q/8\rceil+2)$ intervals per word. On a product of intervals only slot zero changes, by a common degree-below-256 polynomial with the appropriate sign. Distinct choices map to distinct values in either large field. Every template has slot zero in exactly one of these eleven columns, different across templates. The determinant in the varying field element has degree eleven and leading coefficient $\pm1$, so at most eleven choices per product of intervals make it zero. The estimate can be used at each fixed orientation. No union over signs is needed for this honest probability.

## Blocks 0 through 28

Use the [signed-copy result](../signedcopies/body.md) for all except 15, allowing a structural zero block. Its selected cost is below $2^{-63}$. On block 15 expose x and the first five T1 products. At fixed passing L0 masks, on x satisfying test 2, the latter are jointly uniform given x by conditions 1 and 2. Use this raw law before imposing any further selections. In particular on the strip of offsets 32 through 63 the 512 small multiplier cells recover the last half of T1[0], the next three full products and the first half of T1[4]. These are 8,192 uniform words.

To fix the rest of the source, expose the ordinary L0 response relation, the eight B0 and one D0 ordinary products and the binary chain observations in order. All L0 binary steps use only the first 32 big addresses. Thus on the strip $64a+[32,64)$ of any output row a the restricted maps of all observations are known before reading the five T1 products. Vary only this strip and repair x at the tail entry. No earlier step on a binary chain sees such a variation. The ordinary A0 relation costs at most 2,047 coordinates since its reduction is zero, and B0 and D0 cost at most $9\cdot511$. The T1 observations cost at most $5\cdot2048$. No restriction is placed on the values of these other observations when counting a failure.

If a nonzero output functional pulls back into this span, choose any active row. On its strip the other nine outputs disappear. As in [the joint packed list](../signed/repair.md#blocks-16-through-28), one active small factor suffices. Undo its nonzero multiplier and choose scalar pivots. Each pivot has at most $33^2$ values and identifies the packed pair, since the small integers have squared difference sum below q. This recovers the strip's raw words from a list. The probability of a joint rank failure is bounded by
$$
              10q^{128}(33^2)^{16886}q^{-8192}<2^{-87685}.
$$
On the other affine leaves the ten outputs are jointly uniform.

## The first compression product in block 29

Use the **first** [width-256 B1 product](../law/prefix.hpp#L105), denoted B. Its multipliers are the 27 images T1[0] through T1[26] digitized in radix 16. Expose x and just T1[27] through T1[108]. The 27 multipliers before digitization are jointly uniform on the resulting fiber. Indeed the 60 early rows have full rank modulo the later rows through 108 by test 2. For any relation on the first 27 modulo rows 27 through 108, its early coefficients therefore vanish. The tail entry keeps the first 256 tape entries uniform before these T1 observations. We have not observed any B0 product, A0, D0 or T1[109].

The [L1 assembly](../moving/history.hpp#L179) puts the high part of B at big offset 22 of the last block, with a forced last zero. The final T1 digits use 12 entries, consistency uses 2 and the response relation uses 8. All nonzero cells in block 29 lie within offsets $[0,53)$. Fix one physical output a. As in [the quotient comparison](../quotientmix/rank.md), we bound the rank of constraints on B *before* fixing its reduction. All intervals below are half open.

### Which maps are known

The eight ordinary B0 products have just two possible values. At a fixed tap $88j+t$ the label in slice v is $128v+j$, and its sign repeats after two slices. This holds for every address of the eight products. Enumerate all $q^{512}$ possibilities for their two **reductions** for the rank test. This makes the first B0 bit array known in the actual [plane-first order](../independent/sources/akita-params/src/compression.rs#L453). The counting argument uses a union over values. It does not condition the 27 independent images on those reductions.

For each choice allow variations on
$$
 D_a=[16,216)\setminus\big((64a+[0,53))\cup C\big),\qquad
 C=[129,153)\cup[184,195).
$$
For $a=0,1,2$ also allow variations on $J=[224,256)$. For the others take J empty. Extend the variations by the same repair of x beyond address 1,407. No repair overlaps the 640 output entries or the B0 or D0 taps.

On $D_a\cup J$ every S1 entry is known. In row 109 the T0 digits end before column 128. With [the full L0 quotients](../reference/profiles.cpp#L57) the initial consistency is fixed. The A0, B0 and D0 quotient digits are inside the first interval of C. The B0 bit array fills 32 big slots starting three quarters of the way through column 152. The second interval of C covers all later data through the end of the two binary steps. Discard any slot meeting an unknown part. Other S1 rows depend only on x, the input and coins.

After all T1 products are fixed, keep A1 and D1, the other three B1 products, the L0 ordinary products and both earlier binary chains with their true values. On the stated variations the restricted pullbacks, apart from the T1 span, belong to a known scalar space of dimension at most
$$
           P=2\cdot2047+2\cdot511+511+255+4\cdot511=7926 .
$$

* Each ordinary response relation costs 2,047 high coordinates because its reduction vanishes. For A1 any term involving changes in T1 is in the T1 span. On the varying tape its other multiplier uses only the known S1 columns.
* Charge two whole B0 products and D0. Their multipliers are known given x and the input. The first product on B0 bits has a known multiplier and costs 255. The remaining L0 binary products use addresses below 16 and impose nothing on the variations.
* D1 costs 511. Its unknown row-109 contribution uses only addresses 218 and 219. The other three B1 products cost $3\cdot511$. Their only possibly unknown image is T1[109], touching just $[216,224)$. Thus their restrictions here require no knowledge of T1[109] or the first 27 image values.

The order for these observations is the actual affine order, with the L0 observations before T1[109]. This list bounds their span from earlier data. The target tape and the first 16 entries are held fixed on each variation. At L1 the binary chains need only those first 16 entries and the reductions. They are determined after one also fixes the reduction of B. On failed response draws the ring-valued relations and all block-29 observations can still be evaluated without extending the earlier response digitization.

### Counting possible constraints

In each large factor the T1 span on the variations has dimension at most $60+5+1+11+1=78$. The first product B has zero pullback on J. Imposing vanishing there reduces the T1 dimension by at least eleven when J is present, by the template test. The additional scalar maps can still cost at most P by the [quotient-space dimension bound](../quotientmix/rank.md#observations-on-the-restricted-space). Write w for the remaining T1 dimension bound.

| Output a | Size of $D_a$ | w | Difference |
|---|---:|---:|---:|
| 0 | 128 | 67 | 61 |
| 1 | 112 | 67 | 45 |
| 2 | 136 | 67 | 69 |
| 3 | 144 | 78 | 66 |
| 4 through 9 | 165 | 78 | 87 |

An ordinary coefficient functional on B has a 256 by 256 Hankel matrix of rank r. The [eight-slice argument](../quotientmix/rank.md#how-much-of-a-hankel-pullback-can-fit) bounds the intersection with the admissible observation span by $8wr+P$ scalar dimensions. On $D_a$ the multiplier digits are disjoint portions of the first 27 images. Enlarging these images to complete radix-16 digit strings costs less than two. At least $8r(|D_a|-w)-P$ digit pivots are therefore forced if this functional is a constraint. Count at most $q^{2r}$ Hankel sequences of rank r as there. For all ten targets and the guessed reductions the probability of any such rank at least 36 is at most
$$
      20 q^{512}\sum_{r=36}^{\infty}
                 q^{2r}16^{7926-8\cdot45r}<2^{-1443}.
$$
This counts on the uniform 27-image law before imposing the guessed reductions or observing the other products.

Finally fix all the stated observations on their actual fibers and fix the reduction of B. Apply [the high-part mixing estimate](../quotientmix/mixing.md#averaging-after-the-leakage-is-chosen) on the full 128-dimensional output, just as in [the whole-output case](../repairclass/comparison.md#block-29). Each difference of two distinct possible high parts has some nonzero packed slice, a short unit. Its multiplication by the **original marginal** at $U_{64a+22}$ gives the uniform difference required by the squared Fourier calculation. Rank at most 35 gives a common frequency superset of size $q^{70}$, and at most $q^{35}$ frequencies per fiber. Thus the total lost mass on the ten outputs is at most
$$
           5\sqrt{q^{128+3\cdot35-255}}=5q^{-11}<2^{-349}.
$$
This use of the marginal follows the pointwise majorization before integration. It never replaces the conditional tape entry by a new independent sample. Use [the overlap weights](../quotientmix/mixing.md#charging-a-distance-without-changing-a-price) to obtain individual uniform comparisons on a common retained measure.

The [exact calculation](cover.py) pays for the template minor, the two additional blocks, a zero mask sum and the rank exception in test 2 at total selected cost below $2^{-98}$. Including the other 28 blocks stays below $2^{-59}$. No change to a sampler or an acceptance decision occurs.
