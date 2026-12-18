# Two ways to use the existing compression data

## Common experiment

Fix an admitted root and an ordinary query before sampling the [ideal shared setup](../overlap/argument.md#statement-and-scope). Work with the [30-variable direct fp32 schedule](../refs/schedule-catalog.tsv#L94) and [corrected response digits](../reference/README.md#correction-to-the-root-response). We bound the **joint** probability of reaching L3 and exhausting the 4,096 coefficient proposals there. All intervals are zero-based and exclude the right endpoint.

Take $F=\mathbb F_q$ for $q=2^{32}-99$ and $R_n=F[X]/(X^n+1)$. The two [big field factors](../retained/argument.md#scope) of $R_{2048}$ have degree 1,024, with $X^{1024}=\pm983270775$. Use the [repeated-row hypotheses](../eleven/compression.md#experiment). The root digit matrix $M$ has 1,024 rows of 2,560 big slots, with five balanced radix-128 planes per raw polynomial. It repeats every $p\in\{1,2,4,8,16\}$ rows. Every row is nonzero. At least one column in $[43,170)$ is nonzero. In each big field the columns from 1,408 onward span the column image. For the four-reduction argument require those column identities over $F$ on full polynomial columns as well.

Use one prospective draw at each earlier level. The single uniform tape $U$ of 2,560 big entries gives $T_0=MU$ and $T_1=S_1U_{[0,256)}$. On an L0 response pass, the rows of $S_1$ are as follows.

| Rows | Source | Known with independent coins and |
|---|---|---|
| 0–59, denoted $E$ | Six balanced radix-eight slots per response | Fixed input |
| 60–64, denoted $O$ | Partial openings | Fixed input |
| 65 | Last opening and first image digits | $T_0$ |
| 66–108, denoted $L$ | Pure image digits | $T_0$ |
| 109 | Image digits and later data | L0 products |

The [eleven-shift calculation](../eleven/compression.md#one-uniform-image-per-orbit) gives rank at most eleven for $L$ and independence of any ten pure rows distinct modulo eleven, on the full strip $[32,256)$ in both fields, except on mass below $2^{-1384}$. Its proof uses one active marginal per orbit and works even for a rank-one root.

Use the [same two repairs](../eleven/compression.md#repairs-outside-the-measured-addresses). Extend changes below 640 by their negatives at displacement 704. This preserves all eight ordinary L0 compression products B0 and the ordinary opening product D0. Restore $T_0$ in the tail. With scalar identities this also preserves the ordinary response A0. Otherwise we can charge its 2,047 high coefficients. In particular the first 256 tape entries stay uniform after $T_0$ and B0, before measuring A0 or the binary stages. The [first 296 comparisons](../localspan/proof.md#the-first-296-outputs) use matching anchors $s'=s+64$ and the same repairs.

## Which rank statements suffice

Choose a line before sampling. Test it in each big field. Independence modulo rows means independence of their cosets in the quotient by the indicated row span.

* **First quotient.** All 60 rows of $E$ are independent modulo $O,L$ on $[0,256)$.
* **Four reductions.** For each $a=0,1,2,3$, all 60 rows of $E$ are independent modulo $O$ on $J_a=[16,256)\setminus(64a+[14,53))$. On $V=[224,256)$ the rank of $E$ is at least 13. For each $s=0,4,5,6,7$ the 14 rows $s+4i$ for $0\le i<14$ are independent modulo $L$ on all 256 addresses. Use scalar tail repair here.

Let $\delta$ be the mass of an L0 response pass and a failure of the chosen condition on **one prospective draw**, including the randomness of $T_0$ where used. We give the numerical bounds for $\delta\le2^{-46}$. The [placement proof](placement.md) and [count of inputs](counting.md) supply two different ways of meeting this requirement. All these tests are for analysis only.

## The first quotient

The [layout of block 29](../unseen/argument.md#the-available-data) stores the four B1 quotients in positions 22–25. Choose the **first**, with band $[0,27)$, in place of the previous [last-band comparison](../quotientmix/rank.md#experiment-and-target). For each output $a$ its multiplier is the tape entry $U_{64a+22}$.

### Which observations can be fixed

After $T_0$ and B0 expose only $T_1[27,109)$. Their rows are now known. Among the first 27 rows, independence modulo the others can lose at most one direction per field, due to row 65. Indeed in the quotient by $E[27,60),O,L$ all 27 are independent, and we divide by at most one more vector. Choose a basis from them separately in each field and delete the union $I$ of the omissions. Then $|I|\le2$. The resulting common set of at least 25 images is jointly uniform over the big ring conditional on these observations, by surjectivity in each factor. No omitted first-band image has been exposed.

For the rank test vary the following addresses, extending by the two repairs.
$$
 D_a=[16,216)\setminus\Big((64a+[0,53))\cup C\cup
           \bigcup_{i\in I}(8i+[0,8))\Big),\qquad
 C=[129,141)\cup[151,153)\cup[184,195).
$$
All needed maps of these variations, except the first band itself, are known before the retained images. The [suffix exclusions](../quotientmix/rank.md#what-can-be-known-before-testing-the-rank) hide the unknown columns of row 109. In the last B1 band the multiplier from $T_1[109]$ occurs only on $[216,224)$. D1 uses the unknown opening of that row only at 218 and 219. The restriction thus avoids both. The other three bands use no retained image, and all other maps have the [previous observation bounds](../quotientmix/rank.md#observations-on-the-restricted-space). The scalar cost, including a conservative D0 charge, is
$$
 2047+511+255+2047+511+3\cdot511=6904.
$$
This covers A0, D0, the first B0 binary product, A1, D1 and three ordinary B1 products. The first 16 entries and all used target entries are untouched. The T1 pullbacks have dimension at most $w=60+5+2+11=78$ in each big field. Their span is stable under big rotation. The minimum sizes of $D_a$ after any two deletions are 122, 106, 120 and 138 by [enumeration](cost.py). The smallest gap $|D_a|-w$ is 28.

### From high coefficients to a full marginal

Write $B$ for the first ordinary product. For a functional $c\in F^{511}$ of Hankel rank $r$ let $H(c)_{ij}=c_{i+j}$ for $0\le i,j<256$. Apply the [pullback argument](../quotientmix/rank.md#how-much-of-a-hankel-pullback-can-fit) on the new addresses. Its eight copies of the same rank-$r$ image project to four copies per sign. At most $78$ pivot addresses in each sign determine the T1 part in this image. The remaining scalar part adds at most 6,904. A constraint forces at least $8r\cdot28-6904$ scalar pivots on the grid of radix-16 digits. Each varied address reads a different group of a retained raw image. The density cost of enlarging the grid is less than two since $99\cdot27\cdot2048<2^{31}$.

The [finite-field Hankel count of Dwivedi and Grinberg](https://arxiv.org/abs/2109.05415) bounds the number of functionals of rank $r$ by $q^{2r}$ for $r\le255$, with the trivial $q^{511}$ count at 256. Over all four outputs a rank of at least 35 costs at most
$$
 8\sum_{r=35}^{256} q^{2r}16^{6904-8r\cdot28}<2^{-1500}.
$$
The first term is below $2^{-1501}$ and successive ratios are below $2^{-832}$. See [hankelMargin](SideLaw.lean). This is measured on the earlier law.

Now observe the remaining L0 and T1 data, the tape at the used target and initial addresses, A1, D1 and the other three ordinary B1 products. All measurements are affine in order. On their kernel the changes of $B$ form a linear space $K$. Every $c\in K^\perp$ has rank at most 34 on good fibers. Fix also the reduction of $B$. Its remaining 255 high words are uniform on an affine subspace. The [low-rank subspace proof](../quotientmix/mixing.md#a-linear-family-of-low-rank-sequences) bounds its annihilator by $q^{34}$ elements, inside one universal set of at most $q^{68}$. The reduction fixes the binary chain given the initial tape.

The eight radix-16 planes of the high words and the appended zero fill slot 22. For two different high vectors, some packed difference is a unit because its coefficients have magnitude at most 32. Under the **original marginal** of $U_{64a+22}$ the difference of the two outputs is uniform in $F^{128}$. Apply the [full-output Fourier estimate](../localspan/proof.md#full-marginal-with-a-reused-multiplier) with that marginal. Cauchy on the actual annihilator costs $q^{34}$ and extending the sum of squares costs $q^{68}$. The mean total variation on good fibers for each full output is at most
$$
 \tfrac12\sqrt{q^{128+34+68-255}}<2^{-400}.
$$
Use one [overlap weight](../quotientmix/mixing.md#charging-a-distance-without-changing-a-price) for each of the four outputs and charge their sum of losses. The argument permits correlation of the multiplier with all observations. We never give it a fresh seed.

## All four reductions

This alternative uses scalar tail repair. Fix the L0 observations in their [actual order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). Test uniformity of all four reduced B1 products, a total of 1,024 field words, given all of $T_1$ and before observing additional L1 products. The rank test is evaluated over $T_1$ **before** it is fixed. A failed test has a nonzero dual whose pullback belongs to the T1 and L0 observation span. The T1 span on the repaired variations is rotation-stable and has dimension at most $78\cdot2048$ over $F$. A dual has a pair of support bits in the two width-256 factors for each of the four bands. The [arithmetic](cost.py) covers all 255 nonempty patterns.

### Only late bands active

Use variations on $[88,176)$ and $V$. The L0 binary stages are untouched. The joint mass of a prescribed tuple $T_1[66,77)$ is at most $q^{-20480}$ before measuring T1 by ten independent directions per field on $[32,256)$ with both repairs. This entropy estimate may use more addresses than the dual test.

Every B1 pullback vanishes on $V$. The $E$ rank there removes at least thirteen dimensions per field from the T1 span. On the other addresses, bands 2 and 3 see the eleven pure rows in two orders differing by $27\bmod11=5$. On each active small factor the pullback therefore gives a cyclic recurrence $a x_i+b x_{i+5}$ with $(a,b)\ne(0,0)$. As in the [two-band recovery](../eleven/compression.md#up-to-84-early-directions), one row and the pullback recover the tuple, including when one of the coefficients vanishes.

With one active factor [rotation separation](../unseen/argument.md#a-dimension-fact-used-twice) halves the stable dimension. We need at most $65\cdot1024+8192$ projected digit pivots, each with at most 256 possibilities. Shortness makes one projection injective on a digit pair. With both factors active use $65\cdot2048+16384$ ordinary digit pivots, each with at most 16 possibilities. Choose pivots on the preimage in digit coordinates. These two list bounds are equal. There are fewer than $q^{512}$ late duals in total. Thus the failure mass is at most
$$
 q^{512-20480}\,256^{65\cdot1024+8192}<2^{-40939}.
$$

### An early band is active

Use $[0,216)$ for the dual pullback. The first two bands supply the complete groups $[0,27)$ and $[27,54)$ there. The last band never reads $T_1[109]$ on this restriction. The full $[0,256)$ remains available for measuring raw entropy with the two repairs. L0 imposes at most $c=764$ further scalar restrictions from the [four binary products](../lateonly/argument.md#when-only-the-early-product-is-active).

For a fixed dual, retain one or both early groups as specified below. Condition on the other $T_1$ rows through 108, including row 54. Do not condition on row 109. The span for the dual test still includes its **map**, which is known given all L0 observations. If $v$ groups are retained, the rank of their raw measurements modulo these other rows is at least $27v-12$ per big field before scalar restrictions. Indeed $E$ is independent modulo $O$ on the full strip by the test on $J_0$. The pure rows cost at most eleven and row 65 costs at most one. Hence each retained tuple has mass at most $q^{c-2048(27v-12)}$.

Subtract all known pullback contributions before taking pivots. In particular any active late band is now a translation. A rotation bound on a single remaining support applies to the **differences** in this affine space. Scalar restrictions cost at most $c$ dimensions in addition to the stable span.

| Support among early bands | Retained groups $v$ | Bound on the number of retained tuples |
|---|---:|---:|
| Just one factor, possibly in both bands | 1, any active group | $256^{78\cdot1024+c}$ |
| Both factors active in one band | 1, that group | $16^{78\cdot2048+c}$ |
| Two disjoint nonempty supports | 2 | $256^{78\cdot2048+c}$ |

In the first line invert the nonzero component and use the projected digit pairs. In the second invert on the whole ring. In the third each component recovers its own band's projected string. Thus the maps from the corresponding digit variables are injective, and recomposition determines the raw tuple. In all three cases a zero probability for an unattained tuple needs no exception. The maximum list bound times its corresponding atom bound, times $q^{1024}$ for all duals, is below $2^{-280700}$ by [earlyCost](SideLaw.lean). We condition separately for each fixed dual and then sum on the original distribution.

### Paying for the last four outputs

Outside these failures the four reductions are uniform together on the attained fiber after T1. A prescribed pattern of the existing twenty binary slots therefore has mass at most $q^{-1024}$ at that point. The subsequent test takes place before observing the products themselves.

Set $P_a=64a+[27,47)$. On $J_a$ the early rows are independent modulo the openings. Any combination of $E,O$ vanishing there thus has zero early coefficients. The remaining opening combination vanishes on every address because its period divides 22 and $J_a$ covers all residues. Hence extending from $J_a$ to $J_a\cup P_a$ adds no rank for $E,O$. Appending the pure rows costs at most eleven directions and rows 65 and 109 cost at most two more per field. Use a [linear correction on the combined map](../eleven/correction.md#the-target-dimension), followed by the two outer repairs.

The [residual list calculation](../eleven/correction.md#paying-for-the-residual-rank) now costs at most $13\cdot2048$ plus 4,857 scalar observations. On a window of 23 positions within a half, each nonzero dual is active in both small factors. Invert the packing and take bit pivots. Using 96 [weighted windows](../freerows/windows.md#preserving-the-energy-exactly) per output gives
$$
 384\,2^{4857+13\cdot2048}/q^{1024-23}<2^{-542}.
$$
Replacing the windows by the two halves would give a bound above one. The window weights recover the whole energy. Only the individual uniform comparisons are used.

## From the comparisons to exhaustion

For the moment estimates restrict to the common good event and drop unnecessary conditions from nonnegative costs. Both rank conditions are known with $T_0$ and the independent L0 coins. The first 256 setup entries are uniform given just these data. In each [middle layout](../partialrank/rows.md#rank-tests) the ten pure rows distinct modulo eleven are independent. The fourteen selected early rows are independent modulo them by either test. This gives all 24 independent images in that projection, with early multiplicity one. For mixed terms use [the sets of at most six late rows](../characters/rows.md#which-rows-are-needed) distinct modulo eleven. For high terms use the two groups of twelve from the full layout, retaining whole blocks with shared masks and the [block 15 correction](../pairedlaw/kernel.md#correction-to-the-earlier-split). Keep the [opening estimate](../shortspan/openings.md) and the [eleven usable L1 blocks](../shiftprice/earlier.md#from-raw-t0-images-to-16-consecutive-outputs) by activity. These different projections need no joint independence.

The [ledger](cost.log) includes both comparison costs conservatively, the orbit exception, $\delta\le 2^{-46}$ and spare mask allowances of $2\cdot2^{-128}$. Apply [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once, by at most 1.009, and add the already transferred $2^{-119}$ matching allowance. The result is below $2^{-45}$, inside the existing $2^{-30}$ reserve. Keep the previous price functions and [exhaustion calculation](../shiftprice/joint.md#charging-an-exhausted-search).

| Final comparisons | Upper bound in parts per trillion | Rounded up |
|---|---:|---:|
| [First quotient, full outputs](../partialrank/estimate.log) | 6,057,173,873 | 0.6058% |
| [Four reductions, 23 positions](../earlyspan/prices.log) | 6,513,366,020 | 0.6514% |

The second line uses the conservative ceiling from the [direct comparison](../earlyspan/direct.log). None of the changes alter the sampling rule or the 73,231 bytes of the proof.
