# Two uniform reductions on a tape shared across folds

## Experiment

Use the [fixed root and query](README.md#claim-and-scope) with $p\in\{1,2,4,8,16\}$. Here the columns may be arbitrary. Keep [activity and tail span](../localspan/proof.md#inputs). Every row of $M$ is nonzero, there is a nonzero column in $[43,170)$, and columns $[1408,2560)$ span the column image of $M$ separately in the two big fields. The first condition is needed for the digit argument, the second for the accompanying comparisons. Intervals are zero-based and omit the right endpoint.

Let $F=\mathbb F_q$ with $q=2^{32}-99$ and $R_n=F[X]/(X^n+1)$. The [two fields](../retained/argument.md#scope) at width 2,048 satisfy $X^{1024}=\pm983270775$. The same uniform vector $U\in R_{2048}^{2560}$ gives $T_0=MU$ and $T_1=S_1U_{[0,256)}$. Use one prospective draw for each earlier search and fix the independent coins. On a passing L0 response, rows 0–59 of $S_1$ are the six-digit responses $E$. Rows 60–64 are the five complete ordinary opening rows $O$. These 65 rows are known before observing the setup. Row 65 straddles the opening and the image digits. Rows 66–108 contain only image digits. Row 109 includes the nonlinear suffix. See the [assembly](../moving/history.hpp#L120) with the [radix correction](../reference/model.py).

**Claim.** Outside exceptional mass at most $2^{-1384}+2^{-14518}$ on the prospective draws, we can choose a pair of reduced B1 products that is jointly uniform in $F^{512}$ given the L0 observations and all of $T_1$, before observing the remaining L1 products. The pair is determined by $E$. This claim supplies a bound on the probability of a prescribed string of product bits at that point in the history. It makes no statement about the law after recording those bits.

## Cyclic differences of short slots

In the pure rows the entry at $(r,j)$ reads image $i$ and slot $u$ given by
$$
 256r+j-16768=11i+u,\qquad 0\le u<11.
$$
Extend the string of big slots by periodicity with period $L=11p$. Each row advances by 256, a permutation with $p$ cycles of length eleven. Advancing by four rows gives the same orbits. Both orders differ from stepping by $p$ only by an invertible reindexing modulo eleven.

Here is the [short-coefficient argument](../shiftprice/modes.md#ten-late-rows-even-after-the-early-products) with a larger alphabet. Use an eleven-term sequence of big slots, a first difference of two such sequences, or a second difference with signs $+,-,-,+$. Each original coefficient is in $[-4,3]$, so the three absolute bounds are 4, 7 and 14. Work in either big field $K$. **If one nonconstant Fourier mode vanishes in that field's splitting extension, every integer coefficient is constant along the sequence.**

Put $Y=X^{256}$. It has order 16 and degree four over $F$. A primitive eleventh root $T$ has degree five since $q$ has order five modulo 11. Thus $[F(Y,T):F]=20$, $[K(T):F]=5120$, and $1,X,\ldots,X^{255}$ form a basis of $K(T)$ over $F(Y,T)$. Take $T$ corresponding to the missing mode. Separating the 256 lanes gives a vanishing polynomial in each lane,
$$
 P(Y,T)=\sum_{t=0}^{7}\sum_{k=0}^{10}b_{tk}Y^tT^k,\qquad |b_{tk}|\le14 .
$$

Consider multiplication by $P$ on the free rank-80 ring $\mathbb Z[Y,T]/(Y^8+1,\Phi_{11}(T))$. Evaluation after reduction modulo $q$ maps onto $F(Y,T)$ and kills the multiplication image. The determinant is divisible by $q^{20}$ by Smith form. Over the complex numbers it is a product over the eight primitive sixteenth roots and ten primitive eleventh roots. Including $T=1$ in the sum of squared magnitudes gives $88\sum b_{tk}^2$ by orthogonality. The geometric mean bound on the 80 squared magnitudes gives
$$
 |\det|\le (88^2\cdot14^2/80)^{40}\le18973^{40}<q^{20}.
$$
Hence the determinant vanishes. The rational algebra is a field since the two coprime conductors give degree $\varphi(176)=80$. The degree in $T$ is at most ten. Thus $P$ is a multiple of $\Phi_{11}$ over $\mathbb Q(Y)$, so the eleven coefficients are equal there and in the integer power basis in $Y$. See [secondDifferenceNorm](Eleven.lean) and [the arithmetic](quotient.py).

Consequently any such sequence is constant or has every nonconstant mode. For a nonconstant sequence $x$, the map
$$
 \alpha\longmapsto \left(\sum_{i=0}^{10}\alpha_i x_{k+i}\right)_{k\bmod11}
$$
modulo constant output has exactly the constant vectors as kernel. Indeed every nonconstant Fourier coordinate of $\alpha$ must vanish in the kernel, up to reversal of indices. This works for either cyclic orientation. In particular any ten distinct translates are independent modulo constants, since their coefficient vector omits a position. We use the same statement on the transpose.

## One uniform image per orbit

Each orbit visits each slot $u$ once, since $p$ is coprime to eleven. [The digit order](../law/prefix.hpp#L11) fills layer $t$ of slot $u$ from the quotient and remainder of $8u+t$ by eleven, giving its group of 256 words and its digit. At each $t<8$ one of the eleven slots uses digit ten. This top digit belongs to $[-2,2]$ since the centered integer has magnitude at most 2,147,483,598 and the lower digits are in $[-4,3]$.

If any mode is missing in either field, the integer coefficients on this orbit coincide. Hence all eight layers of the slot with $u=0$ are in $[-2,2]$. These are precisely the low eight digits of one group of 256 words of **one** active image. That image is marginally uniform on $R_{2048}$ since a nonzero short entry of the row is a unit [in both fields](../maskrank/counting.md#the-static-hypotheses). A centered word with these eight digits has at most $5^8$ possible residues modulo $8^8$, with at most $2^8$ representatives of each residue. The union over all orbits and both signs costs at most
$$
 16(5^8\,2^8/q)^{256}<2^{-1384}.
$$
The same integer event covers both signs. See [upperDigit, layerAtTop, constantOrbit and wordBudget](Eleven.lean). This calculation precedes any conditioning on the images. In particular it never multiplies probabilities for different images.

On success any ten pure rows distinct modulo eleven are independent on $[32,256)$, which contains a full period. The eleven rows 66 through 76 also have rank at least two on $V=[224,256)$. Indeed the columns 224 and $224+p$ there are distinct shifts of one nonconstant orbit across these rows. These are separate uses of the same event.

## Repairs outside the measured addresses

For every change at address $j<640$, apply the opposite change at $j+704$. The eight ordinary B0 products have identical multipliers there because the slot index modulo eleven is unchanged and the image index advances by 64, a multiple of $p$. For the ordinary D0 opening product, the layer index advances by $8\cdot704=11\cdot512$. The opening row index advances by 512 with the same digit. Within-row evaluation is the same for each row, so equal rows of $M$ give equal partial openings. This cancels D0 as well. The [index checks](geometry.py) include all 640 addresses.

Repair $T_0$ on $[1408,2560)$ by fixed right inverses on the column images in the two fields, combined by CRT. Neither repair changes any other address below 640. When the tail identities hold on the full polynomial columns with the same $F$-scalar coefficients, this also keeps the ordinary response relation A0 fixed by [coefficientwise cancellation](../partialrank/products.md#the-ordinary-observations). Otherwise impose its 2,047 high coefficients. Write $e=0$ or 2,047 respectively.

These repairs also give the [first 296 comparisons](../localspan/proof.md#the-first-296-outputs) by the matching option $s'=s+64$ for $0\le s<59$. Every required anchor is active. Their existing error allowance suffices. Each comparison uses its own observations.

## Choosing the pair

Use the [ordinary measurement order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). At each stage coefficients of the next affine observations are fixed and every attained fiber is uniform. Let $r$ be the **sum** of the ranks of $E$ in the two big fields on all 256 addresses. It lies in $[0,120]$. The [B1 bands](../law/prefix.hpp#L7) start at rows 0, 27, 55 and 82. Each row occupies eight big addresses in its band.

Before observing $T_1$, fix the L0 observations. For a failed rank-512 test on the kernel after all $T_1$, there is a nonzero output dual, with fewer than $q^{512}$ choices. Its pullback on any of the repaired variations must lie in the earlier observation span. The following dimension count is common to both cases.

* The $T_1$ pullbacks have a rotation-stable span of dimension at most $1024(r+36)$ over $F$. Besides $E$ there are five opening rows, two boundary rows and at most eleven pure rows per field. No B1 product uses $V$ because the longest band has 28 rows. Include $V$ in each variation. Vanishing on $V$ removes at least two big directions in each field by the orbit result. The remaining rotation-stable cost is at most $m=1024(r+32)$. Restricting to the addresses of interest preserves that upper bound.
* If there are $c$ additional scalar constraints, their extra cost after imposing vanishing is still at most $c$ by [the quotient injection](../partialrank/products.md#removing-the-directions-unused-by-b1). The rank-test space is determined before seeing $T_1$. The bounds below take $c=2047$ on addresses from 32 onward, or $c=2811$ when using the first 32 as well. The latter includes [all four L0 binary products](../lateonly/argument.md#when-only-the-early-product-is-active).
* Only when the entire dual uses **one** width-256 field factor do we use [rotation separation](../unseen/argument.md#a-dimension-fact-used-twice) to reduce the cost to $m/2+c$. A projected radix-16 digit pair has 256 choices and determines both digits by shortness. When **both** factors are active we use $m+c$ and distinguish the cases below. In all cases take pivots in the preimage on digit coordinates. A linear mixture of two projected digits need not have a 256-value alphabet.

### Up to 84 early directions

Choose bands 2 and 3. Before measuring $T_1$, its tuple on rows 66 through 76 has point masses at most $q^{2047-20480}$ by the ten directions in each field on $[32,256)$ and the repairs. The binary maps are unchanged. This statement uses no independence between the eleven rows.

Restrict the dual test to $[88,176)$ and $V$. At indices $i=11,\ldots,21$ the two bands read $55+i$ and $82+i$. Pure rows repeat after eleven. On each active small factor we therefore see $a x_i+b x_{i+5}$ on an eleven-cycle, up to a fixed indexing, with $(a,b)\ne(0,0)$. Given these values and one projected row, successive substitution recovers the eleven projected rows since five generates the cycle. When a coefficient is zero one can read the rows directly.

For one active factor this takes at most $m/2+2047+8192$ projected digit pivots, including the seed row. For two active factors the **full** seed row and both equations suffice, even if the bands have disjoint supports. The cost is at most $m+2047+16384$ ordinary digit pivots with 16 choices each. The first count dominates. Recomposition recovers the raw tuple. Thus the failure probability is at most
$$
 2q^{512+2047-20480}\,256^{512(r+32)+2047+8192}.
$$

### At least 85 early directions

Choose bands 0 and 1. Keep rows 0 through 53, omitting six rows from $E$. Their joint point masses before measuring $T_1$ are at most $q^{2811-1024(r-12)}$ by full variation on $[0,256)$ with the repairs. Restrict the dual test to the first 216 addresses and $V$. Each retained band now contributes exactly 27 complete rows.

For one active factor, enumerate the other band's 27 raw rows, subtract their translation and recover the selected projected digits with $m/2+2811$ pivots. For two active factors sharing an active band, again enumerate the other band. Invert the shared multiplier on the full small ring and use $m+2811$ ordinary digit pivots. For disjoint supports retain both bands, one per factor. The two projected strings map injectively into the full pullback. Use $m+2811$ projected digit pivots and enumerate **no** raw band. The first cost dominates since $q^{27\cdot2048}\ge256^{m/2}$ throughout the range. This gives
$$
 2q^{512+2811-1024(r-66)}\,256^{512(r+32)+2811}.
$$
See the [three support cases](../freeimage/products.md#three-reduced-b1-products). We need no separate vanishing statement about individual components of a mixed dual.

### Result of the switch

Use only the inequality selected by $r$ on a given earlier fiber. Both choices leave more than 14,518 bits of margin by $q^{1000}>2^{31999}$, [earlyBudget and lateBudget](Eleven.lean) and [the 1,815 checks](account.log) over ranks and nonempty supports. Without the two directions per field from $V$ neither estimate would work at 85. Averaging the single bound and adding the common orbit exception proves the claim. On good fibers the chosen reductions have rank 512 and uniform law by equal affine fiber sizes. We now use that fact [before measuring the products](correction.md#paying-for-the-residual-rank).
