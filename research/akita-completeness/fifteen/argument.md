# Block 15 at the junction of openings and inner images

## Result

Use the [ideal paged setup](../fullrank/review.md#why-the-setup-comparison-is-exact-here), [profile and events](../overlap/argument.md#statement-and-scope) of the earlier calculation. Fix an admitted root and ordinary query independently of the setup and honest coins. Write $J$ for reaching L3 and $H$ for exhausting its 4,096 coefficient attempts. All indices start at zero. This calculation controls **joint** probabilities averaged over the shared setup and draws. It gives no estimate conditional on every earlier transcript as in [Akita, Appendix K, (340)](https://opencryptology.org/2026/1983/text).

Let $G$ hold on reached histories if the rank test below passes on the selected L0 draw, or if the root satisfies any one of the sufficient root conditions in this document. For the latter cases $G$ is automatic, including on the exceptional draws we charge explicitly. No test is added to the prover. Write $E_{15}$ for the sum of the 80 packed cell energies for the ten T2 images in block 15. Write $E_{136}$ for this plus the sum on the [126 earlier designated images](../foldlaw/README.md). Then

$$
 \Pr[J\land G\land E_{15}>427000]<2^{-77},\qquad
 \Pr[J\land G\land E_{136}>5958000]<2^{-77}.
$$

Use the [general loss partition](../overlap/marginals.md#statement) unchanged, including all weights. With $U'=\{0,\ldots,11,14,23,\ldots,29\}$, the reduction is

$$
 \Pr[J\land H]\le
 \Pr[J\land V>3\cdot10^9\land R>5\cdot10^8]
 +\Pr[J\land\neg G]+\sum_{b\in U'}\mathbb E[1_J L_b]+64/10^6.
$$

For roots satisfying one of the [three special partitions](../overlap/marginals.md#six-unresolved-blocks-for-restricted-roots), keep that partition's own $R_*$, weights and designated sets. Then

$$
 \Pr[J\land H]\le
 \Pr[J\land R_*>5\cdot10^8]
 +\Pr[J\land\neg G]+\sum_{b\in\{6,7,8,9,29\}}\mathbb E[1_J L_b]+114/10^6.
$$

For arbitrary roots the earlier reductions remain available. One can always retain the original loss on the failure of $G$ instead of replacing that contribution by its probability. The mass of this failure has not been bounded universally.

## Exposing just the data needed by this block

Start with one proposed draw at each earlier stage. Fix the setup-independent coins including a passing L0 proposal. Drop later admission and stop conditions for the upper bounds on nonnegative quantities. We return to the selected-draw law at the end. Put $q=2^{32}-99$ and $R_d=\mathbb F_q[X]/(X^d+1)$. There is a **single** uniform setup tape, with big entries $U_j\in R_{2048}$ and 16 consecutive small entries in $R_{128}$ per big entry.

Write $M$ for the $1024\times2560$ root digit matrix and $T_0=MU$. The first 60 rows of $S_1$ are the 2,560 response positions expanded into six big entries each in base eight. They are fixed by the root and masks. Use [the corrected radices](../reference/model.py), including in the [reconstruction](../moving/history.hpp). The root opening $E_0$ is fixed by the root and points. Its digits start at big entry 15,360, the $T_0$ digits at 16,768, and the nonlinear part at 28,032 inside row 109. The latter affects $E_1[109]$ and cannot be set to a constant.

For a given tape expose the following affine observations in order.

1. Expose all of $T_0$. Also use the five whole products $T_1[i]=S_1[i]U$ for $0\le i<5$. Their multipliers are fixed before setup. Delay conditioning on the five values when bounding the probability of a short list.
2. Retain the eight ordinary B0 compression products and the ordinary D0 opening product, each at width 256. Their multipliers now depend only on $T_0$ or the fixed coins. The unreduced output uses at most 511 scalars per product. Retain the ordinary root response relation as well. For masks $m_i$ and reduced responses $Z_j=\sum_i m_i M_{ij}$ in $R_{2048}$, the difference of ordinary products
   $$
   A=\sum_i m_i T_0[i]-\sum_j Z_j U_j
   $$
   is zero after reduction. Its high 2,047 coefficients determine it, since the degree is at most 4,094. Thus the extra scalar cost is at most $C=9\cdot511+2047=6646$. If **each entry of $M$ is a constant polynomial**, both $T_0$ and $Z$ are sums of scalar multiples without wrap, so $A$ vanishes even before reduction. Here $C=4599$ suffices. Constancy across positions does not imply this polynomial condition. See the [full quotient construction](../reference/profiles.cpp#L63) and [wrap control](controls.py).
3. The [binary chains](../moving/history.hpp#L74) first take 65,536 bits from the eight reduced B0 values and 8,192 from D0. Retain both ordinary products at width 128, then both products at width 64 using the next bits. They read the first 32, 4, 2 and 2 big entries respectively. All multipliers at a step are fixed by previous observations. This fixes $S_1$, including its suffix, and therefore the [partial openings](../moving/points.hpp#L87) needed here.

For fixed values at these steps the possible tapes form an affine space with the uniform law. The description of each observation depends only on earlier retained values. Every solution of the resulting affine system therefore reproduces those same observations. Other T1 products, B1 and the L1 response relation need not be exposed.

## The two raw readouts

Block 15 consists of small entries 15,360 through 16,383 of $S_2$. The [source assembly](../moving/history.hpp#L175) and [digit packing](../law/prefix.hpp#L10) give the following layout. A group has sixteen small entries encoding 256 raw words in eight base-16 planes.

| Big offset within a T2 row | Encoded values |
|---|---|
| 0–27 | $E_1[96]$ through $E_1[109]$ |
| 28–35 | $T_1[0]$ |
| 36–43, 44–51, 52–59 | $T_1[1],T_1[2],T_1[3]$ |
| 60–63 | First half of $T_1[4]$ |

Call the raw readout on 28–63 $Y$, and on 32–63 $Y'$. Each is recovered from its packed digits. The ten T2 products multiply the **same** packed source by disjoint rows of the tape, row $a$ using big entries $64a$ through $64a+63$. After the observations the ten products are one affine map on the remaining tape. A surjective linear part gives a uniform ten-tuple by equal fiber cardinalities. Failure yields a nonzero tuple of output functionals whose combined pullback belongs to the row space of the observations. This is the [row criterion](../retained/argument.md#row-test).

## Rank test

Use the [two CRT fields](../frequency/argument.md#observations-and-ranks) of degree 1,024 of the big ring. Sum the ranks over the two fields. Define $r_p$ as the rank of $M$ minus the rank of its columns $j\ge p$. For $h,f,t$ take the rank increase over $M$ from adjoining rows of $S_1$, padded with zeros to 2,560 columns. Use rows 1–3 for $h$, 0–3 for $f$ and 0–4 for $t$. These quantities depend only on the root and L0 masks. Put
$$
 e=f+\lceil(t-f)/2\rceil,\qquad e'=h+\lceil(t-h)/2\rceil.
$$
Conditioned only on $T_0$, any individual raw value of $Y$ has mass at most $q^{-1024e}$ and any value of $Y'$ has mass at most $q^{-1024e'}$. Indeed observe the corresponding whole interior products first. On their kernel, vary the larger remaining CRT component alone. Either half of one big polynomial determines that component when the other is fixed. This is injective on all remaining endpoints together. See [endpoints](Suffix.lean). No probability here conditions on the ordinary or binary products.

Take $d=14$ for $C=6646$, or $d=10$ for $C=4599$. Require both lines
$$
\begin{aligned}
 r_{640}+t+d &\le 8e,\\
 r_{64}+t+d &\le 8e'\quad\text{or}\quad r_{64}+t+d+2\le 8e.
\end{aligned}
$$
When both alternatives hold use the first. The choice precedes setup.

## Why a bad pullback forces a short list

Suppose some output multiplier on a row $a>0$ is nonzero. Use any such row, union bounding over nine choices. The entire pullback is supported below $p=640$. Project to offsets 28–63 of that row. Otherwise only row 0 is active and the entire pullback is supported below $p=64$. Use offsets 32–63 for the first alternative or 28–63 for the second. Only the chosen row contributes on the projection. No count of the other nine multipliers is needed.

Let $Z_p$ be the space of functionals supported below $p$, and $\pi$ the projection just chosen. Write $T$ for the span of the whole $T_0$ and five whole $T_1$ observations and $L$ for its extension by the ordinary products in step 2. Conditional on $T_0$, both spaces are fixed. Then $B=\pi(T\cap Z_p)$ has dimension at most $1024m$ with $m=r_p+t$. Indeed the $T_0$ part supported below $p$ has dimension $1024r_p$ by rank-nullity on restriction to the complementary columns. Adjoining the five products costs at most $1024t$ even after support restriction. Also $\dim\pi(L\cap Z_p)\le\dim B+C$. These are [supportedWhole](Suffix.lean) and [rowIncrement](../retained/RowSpace.lean).

The row space of the adaptive binary products is contained in $Z_p$. Subtract its entire contribution before intersecting $L$ with $Z_p$. After projection it vanishes except in the row 0 alternative using 28–63. There, only the first width-128 product can remain. Its restricted multiplier is specified by **8,192 bits** from four big entries. For each of the $2^{8192}$ possible patterns add the projected space of at most 255 ordinary product coefficients. This union is fixed given $T_0$, even though the realized pattern can depend on $Y$. See [removeAdaptive and countAdaptive](Suffix.lean). Charging only one realized space without a conditioning argument can give a false bound, as the five-element example in [the controls](controls.log) illustrates.

Let $a_0$ be 255 in this last case and zero otherwise. For each pattern the enlarged projected space has dimension at most $1024m+C+a_0$. For a functional active on only one small CRT factor it suffices to intersect with the paired subspace $P$ of coefficient pairs $(x,\sigma x)$ for $\sigma^2=-1$. The dimension there is at most $512m+C+a_0$. To see this, $B$ is stable under a simultaneous big negacyclic shift by 64, since whole big products were observed and all address restrictions take whole big entries. The [shift separation](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) gives $2\dim(B\cap P)\le\dim B$. The ordinary and adaptive extensions can increase the intersection by at most their full cost. [pairCharge and listDimensions](Suffix.lean) check this step. Halving the ordinary cost would require a separate invariance argument.

Use the [packed digit argument](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) on the projection. For both small factors active the pullback is invertible, and pivot coordinates in unpacked logical digits have alphabet 16. For one active factor each transformed pivot describes a pair of logical digits. The identity [packedPair](../frequency/Frequency.lean) and $2\cdot15^2<q$ give injectivity on the alphabet of size 256. The dimension-to-list step is [gridCount](../retained/RowSpace.lean). Thus for $N$ candidate rows, $b$ bits enumerated, and $D$ raw scalar dimensions the loss of rank has probability at most
$$
 N2^b q^{-D}\left(q^{128}16^{1024m+C+a_0}
              +2q^{64}256^{512m+C+a_0}\right).
$$
For a projected list this counts possible raw readouts. It does not count all completions by unprojected digits. Apply the atom bound on the $T_0$ fiber, before the additional observations. The [exact comparison](bounds.py) uses the worst allowed $m$ at every possible $e$ or $e'$.

| Case | $N$ | $D$ | $b$ | $a_0$ | Bound |
|---|---:|---:|---:|---:|---:|
| Some higher row | 9 | $1024e$ | 0 | 0 | $<2^{-2100}$ |
| Only row 0, short readout | 1 | $1024e'$ | 0 | 0 | $<2^{-2100}$ |
| Only row 0, enumerated | 1 | $1024e$ | 8192 | 255 | $<2^{-78}$ |

## Root conditions that suffice

Fix any active root column $k$ before drawing masks and choose $i$ with $M_{ik}\ne0$. Each nonzero short entry is a unit in both big factors by the [short-pair bound](../retained/argument.md#scope). On a passing draw all six response slots at $k$ can vanish only if $Z_k=0$. Fix every mask other than $m_i$. The equation $m_i M_{ik}=-\sum_{b\ne i}m_b M_{bk}$ determines at most one $m_i$ because multiplication by $M_{ik}$ is invertible and stride-32 embedding is injective. The [unfiltered stream](../refs/stream.rs#L10) has [128 bits at L0](../mixed/argument.md#reading-a-mask-from-low-bits). Thus the joint exception before the first-passing comparison costs at most $2^{-128}$.

* **Spanning tail with middle activity.** Suppose columns 640 and above span in both factors, and some active column lies in 43–169. Its six slots are contained in rows 1–3 together, even when split between rows. A nonzero row there adds rank in each factor, since no nonzero root observation is supported within the first 256 columns. Thus $h\ge2$ except for the stated mask exception, $r_{640}=r_{64}=0$, and [middle](Suffix.lean) applies. This includes the three [repeated inputs](../reference/profiles.cpp#L23) since their column pattern repeats every five slots and has an active digit.
* **A small rank loss with early activity.** If $r_{640}\le2$, $f\ge2$ and the scalar-polynomial condition applies, [early](Suffix.lean) suffices. For arbitrary polynomial entries with these ranks, $t\ge3$ also suffices by [extraRow](Suffix.lean). These are draw tests unless the ranks are justified from the root.
* **A root-only example for the scalar case.** Suppose $M$ has constant polynomial entries and rank one in each factor. Let $A$ be the common support of its nonzero rows. Take an active $k$ whose six slots are within a single row $r\in\{0,1,2,3\}$. If the possible support $\{(6j+i)\bmod256:j\in A,\ 0\le i<6,\ \lfloor(6j+i)/256\rfloor=r\}$ misses some column of $A$, a nonzero response row there cannot be proportional to a nonzero row of $M$ in either factor. See [outsideSupport](Suffix.lean). This gives $f\ge2$ outside the mask exception. Examples have support $\{1\}$ or $\{43,64\}$. Support $\{0\}$ with a single unit scalar can have $f=t=0$, motivating [the independent support proof](sparse.md).
* **Sparse inputs and zero.** The [direct strip test and single-row extension](sparse.md) do not need the rank test. For the identically zero root, $S_1$, the block source and all ten outputs here vanish. Its block loss is zero.

## Cost at the original parameters

Choose a sufficient route before setup, preferring a root certificate if available. The probability of a rank or activation exception on the chosen route is below $2^{-78}$ before selection, including the $2^{-128}$ charge when needed. The [integer and rational checks](bounds.log) add the exact worst-case estimates before rounding. On good observation fibers the ten outputs are jointly uniform or the entire block is zero. This is a local calculation for this one block. No other block's outputs need to be independent of it.

For the nonzero uniform branch the [packed energy moment](../frequency/verify.py) at $1+207/65536$ bounds the tail above 427,000 by $2^{-95}$. Use the [first-passing comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) of 1.009, and union with the previous $2^{-90}$ bound for 126 designated images to get the energy claims. For the loss, the 80 physical columns are 416–495, all type zero. Each partition uses the same group of ten, rate 16 and fee 3,577,541,051. With $w$ its partition-specific weight, $p_0$ the balanced digit tail above 7,616 and $u$ the preselection exception, [the marginal comparison](../overlap/marginals.md#why-the-covered-parts-are-cheap) gives
$$
 \mathbb E[1_{J\land G}L_{15}]
 \le 1.009\left(u+\frac{q}{q-99\cdot1280}\left(80p_0+w2^{-13}\right)\right).
$$
The bounds per trillion for the general, tail, two-band and one-band partitions are respectively 2,417,060, 3,294,148, 2,732,329 and 3,294,148. Bound the rest by $\Pr[J\land\neg G]$ since $L_{15}\le1$. Apply [dropLoss](Suffix.lean) to the previous additive allowances of 61 and 110 per million. This gives the displayed reductions with room for rounding.
