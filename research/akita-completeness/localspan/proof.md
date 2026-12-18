# A local condition for reaching L3 and exhausting its attempts

## Inputs

Use the [ideal experiment](../overlap/argument.md#statement-and-scope), fixed admitted root and fixed ordinary query of the [claim](README.md#what-is-bounded). Put $q=2^{32}-99$, $F=\mathbb F_q$ and $R_d=F[X]/(X^d+1)$. The big ring $R_{2048}$ has [two field factors](../retained/argument.md#scope) with $X^{1024}=\pm983270775$. Check all big ranks in both fields. Positions start at zero and intervals omit the right endpoint.

The root digit matrix is $M\in R_{2048}^{1024\times2560}$. It uses the admitted five radix-128 digits. Keep two conditions.

* All rows are active, meaning nonzero. At least one column from 43 through 169 is active.
* Columns $[1408,2560)$ span the column image in each big field. Choose a fixed linear repair there for arbitrary changes before 1,408, using CRT to combine the two maps. They need not agree over $F$.

Use the [activity consequences](../partialrank/rows.md#inputs-and-events) for the opening moments, eleven usable blocks and boundary comparisons. The setup is one uniform vector $U$ of 2,560 big entries with $T_0=MU$ and $T_1=S_1 U_{[0,256)}$. Analyze one prospective draw at each earlier level and fix independent coins as appropriate. Use a passing L0 proposal when using response digits. Charge [first-passing selection](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once. No rank or probability estimate below conditions on eventual arrival at L3.

In the [corrected assembly](../reference/model.py), rows 0 through 59 of $S_1$ are responses $E$, rows 60 through 64 are five full openings $O$. All are fixed independently of $U$ at this point. Row 65 mixes openings and image digits. Rows 66 through 108 use only $T_0$ digits. Row 109 contains the nonlinear suffix.

One may keep the [previous hypothesis](../quotientmix/README.md#claim) $\Delta=\sum_{\pm}(1024-\operatorname{rank}_\pm M)\le42$. In that case retain the previous comparisons through the common deletion and go to [the improved unused rank](#using-all-128-coordinates). The next two tests give a separate sufficient condition with no $\Delta$ term.

## Two tests in place of global rank

**First test.** Take $C=[256-w,256)$ with $32\le w\le256$ and $V=[224,256)$. For $66\le r\le108$ and $j\in C$ write
$$
 256r+j-16768=11i+u,\qquad 0\le u<11.
$$
Collect the set $I$ of indices $i$ read. Identify rows of $M$ in $I$ equal up to sign. Require one representative from each class to form an independent set of rows in each big field. These images are jointly uniform over the big ring by CRT and equal linear fiber sizes. No other images are exposed for this test.

Over each big field make a formal $43\times w$ matrix $A$ with symbol $x_{M[i,:],u}$ at $(r-66,j)$. Exactly equal rows reuse symbols. Opposite rows use different formal symbols. Require the following rank witnesses over the field or any extension.

1. On every passing prospective L0 proposal, let $W$ be the span of $E,O$ on $C$. Some assignment makes the 43 rows of $A$ independent modulo $W$.
2. Some assignment gives rank 32 on $V$.

The two assignments and the two signs can differ. A fixed larger space containing every $W$ is sufficient. See [a cyclic criterion](#a-cyclic-criterion) and [three explicit patterns](examples.md#one-to-four-dimensions). The assignments are only tests for a nonzero polynomial. They need not correspond to a possible setup.

**Second test.** Use either of these alternatives, each depending on $M$ alone.

* **Matching rows.** For each $0\le s<59$ choose $59\le s'<128$ such that $M[128v+s,:]=M[128v+s',:]$ for all $0\le v<8$. This equality is exact, including sign.
* **Independent auxiliary rows.** Require the 24 rows $\mathcal A=\{128v+s:0\le v<8,\ s\in\{77,78,79\}\}$ to be independent. Put $H_a=64a+[32,64)$ and $I_a=\{128v+\lfloor j/11\rfloor:0\le v<8,\ j\in H_a\}$. For each $0\le a<10$ and $i\in\{862,864,959,961\}$ require row $i$ to increase the rank of $\mathcal A\cup I_a$ by one. Use both signs in all tests. Each comparison uses at most 57 rows. Independence of every set of size 57 suffices, though only the indicated sets need checking.

## A cyclic criterion

Suppose equal rows with indices in $I$ have indices congruent modulo $p$. Distinct rows may have congruent indices. Put $L=11p$ with $p\ge1$, $q\nmid L$, and $g=\gcd(256,L)$. If $\dim W\le b$ for every passing draw, the following suffices for both formal ranks.
$$
 \min(w,L)-b>42g .
$$
One can always use $b=65$.

Pass to an algebraic closure. For each of the $L$ distinct roots $z^L=1$ consider the vector $(z^j)_{j\in C}$. Their span has dimension $\min(w,L)$ by the consecutive Vandermonde minor. Modulo $W$ choose independent projected vectors numbering at least $\min(w,L)-b$. At most $g$ roots have any given 256th power. By [frequencyCount](LocalSpan.lean) we can retain 43 independent vectors whose $z^{256}$ are distinct. Assign the symbol at $(i,u)$ the sum of $z^{11i+u}$ over those 43 roots. Congruence makes the assignment consistent on repeated symbols.

At $r=66+h$ the entry is now $\sum_z z^{128+256h+j}$. The resulting rows come from the chosen vectors by multiplying by the invertible diagonal of $z^{128}$ and then by the transpose Vandermonde in $z^{256}$. Hence the 43 rows are independent modulo $W$. For the unused columns take any 32 of the roots and the analogous assignment using just them. The first 32 rows on $V$ have two invertible Vandermonde factors. See [cyclicFactor, shiftDet and prefixDet](LocalSpan.lean). The [small test](controls.py) checks all 19,608 lines in a six-dimensional example, including repeated powers, and 343 cases where all shifts coincide.

## Passing from formal rank to actual rank

Choose a basis of $W$ and append the 43 formal rows. One maximal minor is a nonzero polynomial over the original field because it is nonzero at the assignment over the extension. Its total degree is at most 43. The unused-column rank gives another nonzero minor of degree at most 32. The choices can be fixed from the input and independent coins before measuring $T_0$. There is no union over assignments, bases or column choices.

The [actual digit count](signed.md) gives a combined failure probability below $2^{-504}$ without opposite representatives and below $2^{-71}$ even when opposite rows occur, including both fields and both minors. A short digit slot is filled by eight native planes in [the given order](../moving/history.hpp#L120). Signs are handled before the balanced radix conversion.

Consequently the following comparisons hold.

* At $T_0$ and the independent L0 coins alone, the first 256 entries of $U$ remain uniform by the tail repair. The selected late rows for the [mixed terms](../partialrank/rows.md#rank-tests) are independent. The ten late products for the [middle terms](../pairedlaw/kernel.md#what-is-averaged-first) are uniform even given the fourteen early products. Any relation on all 256 columns would restrict to one on $C$. The moment arguments remove later restrictions on nonnegative integrands before averaging, so no binary-stage observation is fixed here. There is no independence requirement within the early rows.
* The last 27 pure rows, indices 82 through 108, are independent modulo rows 0 through 64 and 66 through 81. Adding row 65 loses at most one in each field. Remove at most one index per field to restore independence. Deleting their union leaves at least 25 rows independent modulo rows 0 through 81 simultaneously. [omitTwo](LocalSpan.lean) checks the size. All these rows are known given $T_0$ and coins. Row 109 is excluded.
* The rank on $V$ is 32 already from the pure rows. Those directions are available on the restricted setup variation used below.

## Keeping the first compression products fixed

After fixing $T_0$ the eight ordinary B0 products are linear observations. A change at big address $j=11s+u$ is multiplied by slot $u$ of the digits of $T_0[128v+s]$ in band $v$, with the [same native order](../moving/history.hpp#L120). For each variation on $[0,640)$ we need an extension preserving B0 and $T_0$ without other changes below 640.

In the matching case apply the opposite variation at $11s'+u$. Add corrections if addresses coincide. All eight ordinary product changes cancel. Then repair $T_0$ on $[1408,2560)$, beyond B0. The correction is fixed before any tape value. The ordinary B0 values themselves may be dependent.

In the independent case vary the 33 entries $11s+u$ for $77\le s\le79$. Before measuring B0 the 24 auxiliary images have their independent uniform marginal. Use the [ordinary Hankel pullback](../freeimage/products.md#eight-ordinary-b0-products). A dual consists of eight length-511 sequences, each with $256\times256$ Hankel matrix $H(c)_{ij}=c_{i+j}$. For maximum rank $r$ there are at most $q^{16r}$ duals by the [exact count](https://arxiv.org/abs/2109.05415) for $r\le255$ and the trivial count at 256. The three residues, eight groups and ten lower digit planes give 240 disjoint vector equations. Fix all bands except one of maximum rank on the independent lower-digit grid. Each equation forces at least $r$ pivot digits. Enlarging all the auxiliary words to $2^{32}$ possibilities costs less than two by $(2^{32}/q)^{24\cdot2048}<2$. Thus failure of surjectivity costs at most
$$
 2\sum_{r=1}^{256}q^{16r}8^{-240r}<2^{-206}.
$$
On success choose a right inverse from just those 24 images. Correct B0 there and repair $T_0$ on the tail. This preserves an arbitrary variation below 640 in either case. In particular those 640 entries are uniform given $T_0$ and B0 on attained good fibers.

### The first 296 outputs

Retain the [240 image and ten block 15 comparisons](../partialrank/products.md#the-first-296-comparisons) from activity and tail span. For blocks 6 through 9 restrict to $H_a$ in the second test. The binary stages refer only to addresses below 32. After the repairs only the ordinary response and opening maps remain, of total dimension at most $d=2047+511=2558$ even with CRT-only repair. Their restrictions are known without measuring their values. The contribution from varying the tape in the response relation uses the fixed root response since $T_0$ is preserved.

For the matching case the maps are fixed independently of $T_0$. In the independent case their corrections are determined from the auxiliary images and $I_a$. Fix just these images for the list count. In the two cases respectively the designated anchor remains marginally or conditionally uniform. Do not fix every other image. Use the following [slot enumeration](limits.log).

| Block | Anchor | Row | Usable columns inclusive |
|---:|---:|---:|---:|
| 6 | 862 | 102 | 139–148 |
| 7 | 864 | 102 | 160–170 |
| 8 | 959 | 106 | 182–191 |
| 9 | 961 | 106 | 203–212 |

Both response planes at $64a+3j-64b$ and its successor are in $H_a$. No other output sees either repair. Use the [full cost for either factor](../partialrank/products.md#blocks-6-through-9), $N(d)=q^{128}16^d+2q^{64}256^d$. Two list hits for distinct masks recover at least ten slots by [subtraction at a common offset](../response/response.md#a-list-and-two-masks). Hence their probability is at most
$$
 N(d)^2\,8^{256(88-80)}/q^{2048}<2^{-14365}.
$$
The equal-mask term is $2^{-129}$ times the single-hit probability. The second moment argument costs at most $40(2^{-129}+2^{-130})$ across all choices. For the [six late outputs](../partialrank/products.md#last-six-outputs-of-block-29), row 108 has a complete slot from an active image. The same two repairs work and the cost is at most $q^{-2048}+6N(d)/q^{1024}<2^{-9999}$. Each comparison uses its own marginal at the appropriate point in the history.

## Using all 128 coordinates

### Two ways to count free directions

For the local tests, fix $T_0$, the ordinary B0 values and the earlier coins. Expose just $T_1[0,82)$. The first 256 setup entries were uniform before this last observation. The retained 25 or more images are therefore jointly uniform given the data, by the rank modulo all 82 rows. The unused rank is 32. Neither the ordinary A0 and D0 values nor the binary stages have been exposed.

Under the global hypothesis instead, keep the [common deletion](../quotientmix/rank.md#one-deletion-works-in-both-factors) and earlier B0 proof, giving 26 retained images at this point. Improve the rank guarantee on $V$ to 20. In [the projected-row count](../partialrank/rows.md#local-density-and-digit-count) take 43 pure rows, zero initial dimension and $\ell=24$. A rank below 20 would let a choice of 19 rows span the others. The rows use disjoint raw images on these columns, with at least 744 bits per group of 256 words on the comparison grid. The cost including both signs is at most
$$
 4\binom{43}{24}2^{32768\cdot42-256\cdot24(744-24\cdot19)}
 <2^{-390000}.
$$
This probability is calculated **before** conditioning on $T_0$. The test and choice of omitted rows are then determined by $T_0$ and the independent coins.

### Controlling the final product

For each target $a<4$ in block 29 let $B$ be the last ordinary B1 product. Use the [restricted variations](../quotientmix/rank.md#what-can-be-known-before-testing-the-rank). Start with $[16,216)$, delete $64a+[0,53)$ and the 25 columns $[129,141)\cup[151,153)\cup[184,195)$ where the multiplier could still be unknown. For each omitted row $82+i$ remove $8i+[0,8)$. Call the result $D_a$. Add $V$ when $a<3$. Both repairs miss all 256 T1 addresses. Although the rank on $C$ can use the first 16 positions, the later restricted variations do not use them. These are different steps.

The [observation table](../quotientmix/rank.md#observations-on-the-restricted-space) is unchanged on this smaller space. A0, D0, the B0 binary product, A1, D1 and the first three B1 bands have restricted pullbacks known before the retained images are observed. They cost at most $2047+511+255+2047+511+3\cdot511=6904$ base-field dimensions. The T1 pullback has dimension at most 110 in each field. On $V$ the pullback of $B$ vanishes. Intersecting the T1 space with this vanishing condition removes at least the unused rank in each field when $a<3$. Adding the other observations still costs at most 6,904 by the quotient injection. Let $w_a$ be the resulting bound for T1 alone, before the scalar charge.

| Hypothesis | Omitted rows | $w_0,w_1,w_2,w_3$ | Lower bounds for $\lvert D_a\rvert-w_a$ |
|---|---:|---|---|
| Combined deficit at most 42 | 1 | 90, 90, 90, 110 | 40, 24, 38, 36 |
| Local tests | 2 or fewer | 78, 78, 78, 110 | 44, 28, 42, 28 |

The [enumeration](limits.py) begins with 138, 122, 136 and 154 positions before omissions. Each omission costs at most eight.

For a constraint on $B$ of Hankel rank $r$, projection of the eight copies of the same Hankel image to either big field lies in four copies. Determining the projected T1 pullback at $w_a$ pivot positions therefore costs at most $4rw_a$ scalar dimensions in that field. The [pullback count](../quotientmix/rank.md#how-much-of-a-hankel-pullback-can-fit) forces at least $8r(\lvert D_a\rvert-w_a)-6904$ scalar pivots in the radix-16 digit grid of the retained images. The grid enlargement still costs less than two. We need at most 26 images and only their indicated disjoint groups. Dropping further rows can only reduce this density charge.

Summing over four targets and all ranks from 40 gives
$$
  8\sum_{r=40}^{256}q^{2r}16^{6904-8\cdot24r}<2^{-540}.
$$
The bit margin before the factor eight starts at 544 and grows by at least 704 per rank. On good fibers every constraint has rank at most 39. This event uses the current multipliers, so it can be tested before conditioning on the remaining measurements.

### Full marginal with a reused multiplier

Use the [affine quotient argument](../quotientmix/mixing.md#the-remaining-affine-space) with $R=39$. Fix the remaining observations and the reduction of $B$. Its high 255 coefficients are uniform on an attained affine fiber. The dimension argument there requires $2R<256$ and $q>R$. It bounds the actual annihilator by $q^{39}$ frequencies. The union of possible frequencies is contained in a fixed set of size $q^{78}$ by the Hankel count.

Use the identity projection on all of $R_{128}$ in [the packed difference](../quotientmix/mixing.md#one-setup-entry-and-one-half). A nonzero difference slice is a unit, so the difference is uniform on all 128 coordinates under the original marginal of $U_{64a+25}$. The same orthogonality identity gives mean squared Fourier coefficient $q^{-255}$ for each fixed nonzero output frequency and fixed input frequency. After Cauchy on the actual annihilator, enlarge the nonnegative sum to the fixed set before averaging. The [averaged variation estimate](../quotientmix/mixing.md#averaging-after-the-leakage-is-chosen) becomes
$$
 \mathbb E[1_{\rm good}\operatorname{TV}]\le
 \tfrac12\sqrt{q^{128+39+78-255}}=\frac1{2q^5}<2^{-160}.
$$
The observation fiber can depend on that same setup entry. The estimate uses its original marginal once the upper bound depends only on that entry.

Use [four overlap weights](../quotientmix/mixing.md#charging-a-distance-without-changing-a-price), one per target. The total discarded good mass is below $4\cdot2^{-160}$. The common retained measure is dominated for each of the four full marginal comparisons separately. It preserves the inner law of a fresh L2 proposal. There is no assertion that the four target images are jointly independent.

### Probability ledger

On the local route [limits.py](limits.py) adds the two minor tests, auxiliary failure, 40 response tests, six late comparisons, high Hankel ranks, four distances, $57/2^{128}$ for marks and the existing $2^{-121}$ allowance. After multiplication by 1.009 this is below $2^{-119}$ without opposite types. [signed.py](signed.py) permits the larger combined minor cost $2^{-71}$ and gives a total below $2^{-70}$. On the global route the [previous ledger](../quotientmix/bounds.log) still fits with the stronger unused-column test and smaller rank and variation losses. Even adding $2^{-390000}$ fits the unchanged $2^{-30}$ allowance.

For the same 300 images use the [full marginal price calculation](../freeimage/rejection.py) with each of the last four images its own group. Keep the cutoff over all 2,400 digit cells. Retain the [coupled middle and high moments](../pairedlaw/kernel.md#keeping-whole-blocks-together), opening charges and [exhaustion argument](../shiftprice/joint.md#charging-an-exhausted-search). [ceilings.py](ceilings.py) recomputes the mean, reciprocal bound, five fourth-norm bounds, tail and reserves. It checks the upward rounding, enumerates the same missing rows across all 512 positions and also checks the unrounded arithmetic for zero and 57 marks. With all marks the unrounded calculation rounded up at $10^{-12}$ is $8997560100/10^{12}$. At $10^{-6}$ resolution the ceiling is 8,998 parts per million.
