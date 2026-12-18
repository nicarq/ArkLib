# Restoring compression products with dependent root images

Use the [inputs, ranks and notation](rows.md). Measurements refer to the same setup tape. At each stage we expose only values determined by an affine map with coefficients fixed by the preceding measurements. Each attained fiber is uniform. A rank failure gives a nonzero output functional with pullback in the earlier observation span. We count the exceptional sets **before** conditioning on later observations. The rank conclusions can subsequently be used on their respective fibers.

## The ordinary observations

Use the [L0 assembly](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). After T0, the eight ordinary width-256 compression products B0 and the opening product D0 each have at most 511 scalar coordinates. The difference A0 of the two ordinary response products vanishes after reduction. Its high 2,047 coefficients suffice. Coefficientwise scalar repair on $L$ preserves A0 because it uses identical scalar column identities at each polynomial coefficient. With just CRT repair we charge the entire 2,047. See [the control](README.md#two-related-examples) for an actual difference. The binary stages of L0 read the first 32, 4, 2 and 2 big addresses.

### Select auxiliary residues

In each field choose a row basis of $M$. At most 42 indices are absent from one or both bases. Among residues $59\le s<128$, delete any residue of these indices. Even after excluding eight further residues there are at least $69-42-8=19$ available. Use any eight. All 64 rows $128v+s$ for $0\le v<8$ now lie in both bases. Their raw images are jointly uniform before the observations.

Restrict the B0 map to the 88 addresses $11s+u$, $0\le u<11$, balancing on $L$. They are in $[649,1408)$, away from all 640 T2 addresses. The [eight-residue proof](../freeimage/products.md#eight-ordinary-b0-products) applies verbatim to the **ordinary** products. For maximum Hankel rank $r$ there are at most $q^{48r}$ duals and 640 disjoint lower-plane equations forcing at least $r$ digits apiece. The grid comparison gives an exception at most
$$
 2\sum_{r=1}^{256}q^{48r}8^{-640r}<2^{-382}.
$$

Off this event there is an $F$-linear right inverse determined by just the 64 auxiliary images. For any variation below address 640, apply the inverse to cancel the B0 change and balance T0 on $L$. D0 and A0 can see both changes. Their total charge is $e=511$ for scalar repair and $e=2558$ otherwise. The repair map is the identity on the original coordinates below 640. Where we invoke rotation invariance below, it is only for map components reading these coordinates.

## The first 296 comparisons

The [240-image consequence of tail span](../overlap/marginals.md#six-unresolved-blocks-for-restricted-roots) and the [ten block 15 comparisons](../fifteen/argument.md#root-conditions-that-suffice) need only CRT span and middle activity here. For the other 46 outputs we give the changed arguments in detail.

### Blocks 6 through 9

Fix $b$ in 6 through 9 and a candidate active output row $a$ in 0 through 9. Use
$$
 H_a=64a+[4,64),\qquad I_a=\{128v+\lfloor u/11\rfloor:0\le v<8,\ u\in H_a\}.
$$
These are big addresses and the image indices needed to determine the B0 map on the original variation. The residues in $I_a$ are below 59.

A candidate anchor is $i\notin I_a$ with $16768+11i=256r+j$, $r<109$, having at least nine $k\in[j,\min(256,j+11))$ with $4\le3k-64b<63$. These positions read the two response planes at $64a+3k-64b$ and $64a+3k+1-64b$. The [enumeration](bounds.log) and [reverse enumeration](controls.log) give the following counts across the ten $a$.

| $b$ | Minimum candidate count | Maximum number of candidate residues at least 59 |
|---:|---:|---:|
| 6 | 44 | 6 |
| 7 | 48 | 7 |
| 8 | 48 | 8 |
| 9 | 48 | 8 |

For a fixed $b$ the union of candidate residues at least 59 over **all** $a$ is the same set as for any one $a$ because the exclusion $I_a$ only touches smaller residues. Choose the auxiliary residues for this $b$ avoiding that set. This takes four B0 tests, plus a fifth common one for the remaining comparisons.

In each sign take a basis of the conditioning rows $I_a$ and the 64 auxiliary rows, and extend that basis to a full row basis. The union of the two complements has size at most $\Delta$. The candidate set is disjoint from the conditioning rows. Since its cardinality exceeds $\Delta$, some candidate belongs to both extensions. Its T0 image is uniform given the conditioning images. It need not be fresh given every other image. This choice is deterministic from $M$ and the positions.

The binary product on the B0 bits may now see the variation on $H_0$. This costs 255 more ordinary coefficients. Its multiplier depends on the **value** of B0. Given all T0, on success of the auxiliary test, B0 is uniform on its full ordinary output space by the right inverse. At this stage we have fixed neither A0 nor D0. In particular, conditional on the conditioning images with good auxiliary rank, B0 is independent of the candidate anchor. We may fix B0 together with those images in the list count. The other binary products read addresses below four.

Before testing final rank, expose all the L0 measurements required to fix $S_1$, just as in [the response proof](../response/response.md#which-observations-matter). On the variation with B0 restored, only $d\le2558+255=2813$ scalar observations remain. Their **maps** depend on the conditioning images, the already fixed B0 bits, input and independent L0 coins. The realizations of A0, D0 and the binary products are irrelevant to the list. No L1 mask is used to construct it. No other output row sees the corrections. For any restriction with $d$ arbitrary observations take
$$
 N(d)=q^{128}16^d+2q^{64}256^d .
$$
This follows from the [short-pair pivot count](../response/response.md#a-list-and-two-masks) with the full dimension $d$ even on a single small factor. In particular no shift symmetry is assumed for the corrected map.

For two distinct L1 masks at row $r$, two list hits with passing responses determine the nine input slots. The [two-mask divisibility argument](../response/response.md#a-list-and-two-masks) eliminates the common additive offset, even if it contains the hidden value. Filling the remaining planes bounds the probability by
$$
   N(2813)^2\,8^{256(88-8\cdot9)}/q^{2048}<2^{-4100}.
$$
This uses the uniform anchor at the earlier stage, without conditioning on the unknown offset. At fixed tape the equal-mask term in the second moment is $2^{-129}$ times the single-hit probability. Thus the earlier second moment estimate gives at most $2^{-129}+2^{-130}$ for each active-row choice. Union over 40 gives less than $2^{-123}$. Good fibers give a whole uniform ten-tuple per block.

### Last six outputs of block 29

Use the [complete slot in row 108](../response/boundary.md#six-outputs-with-a-root-test). With exception at most $q^{-2048}$ the row has a unit entry. Given T0 the first 256 addresses are free by CRT repair. Thus the last half of $T_1[108]$ is uniform in $F^{1024}$. Vary the first four big entries at any active output row from 4 to 9, repairing B0 and T0. All these addresses are at least 256, beyond T1, B1, D1, both binary stages and the L1 response. On that variation the residual A0 and D0 maps are already fixed by T0 and the independent coins. Losing rank would put the eight digit planes of the uniform half on the corresponding list. The total exception is at most $q^{-2048}+6N(2558)/q^{1024}<2^{-9999}$. This comparison is joint across the six rows.

## Three or four B1 reductions

Use the [band cuts](../law/prefix.hpp#L8). Take indices $11\le i\le26$. On big addresses $8i$ through $8i+7$ the four bands read all digits of T1 rows $i,27+i,55+i,82+i$, respectively. Use all $k=4$ bands under the early test $G$. With the tagged test take $k=3$ and omit the first band.

First expose the L0 measurements. At fixed $S_1$, vary the addresses in $[32,256)$, repair B0 and T0, and charge $e$ for D0 and A0. Both L0 binary stages are untouched. The selected early rows have full rank on this interval. Among all 43 pure late rows the [rank test](rows.md#rank-tests) loses at most one direction modulo all early rows in each big field. Restricting to the selected 32 late rows cannot increase their deficit. The rank of the $16k$ raw T1 rows is therefore at least $(16k-1)2048-e$ over $F$, even if the missing rows differ by sign. This gives a maximum mass of $q^{e-(16k-1)2048}$ for any one prescribed tuple, before T1.

Next expose all T1. On its residual kernel test the $k$ reduced B1 products for full scalar rank $256k$. Their digit multipliers are fixed at this stage. Consider a nonzero dual. Restrict the variation to the 128 selected addresses $[88,216)$ and, in the CRT-only case, also $[224,256)$. Use the same B0 and T0 repairs. The possible pullbacks belong to $W+P$, with $W$ the rotation-stable span of the T1 observations of dimension at most $110\cdot2048$ and $\dim P\le e$. These spaces depend on the earlier L0 data. This argument takes no measurement of B1.

### Removing the directions unused by B1

No B1 band is longer than $28\cdot8=224$ addresses. In the CRT-only case the pullback is zero on $[224,256)$. The restriction of $W$ there has dimension at least $12\cdot2048$ by the fourth [rank test](rows.md#rank-tests). If $Z$ is the space vanishing there, $W\cap Z$ is still rotation-stable and has dimension at most $98\cdot2048$. The quotient $((W+P)\cap Z)/(W\cap Z)$ injects into $(W+P)/W$, so it costs at most $e$ more. See [invisible](PartialRank.lean). Projecting back to the selected addresses preserves the bound and the rotation symmetry. Write $m=98\cdot2048$ here and $m=110\cdot2048$ with scalar repair.

The [joint dual argument](../freeimage/products.md#three-reduced-b1-products) works for any number of bands with this layout. A single active small factor permits $m/2+e$ pivots by [rotation separation](../unseen/argument.md#a-dimension-fact-used-twice). Retain one band active there, with at most 256 short pairs per pivot. With both factors active and one band active on both, retain that band with $m+e$ full-digit pivots of 16 choices. With disjoint supports retain two bands, one per factor, and $m+e$ pivots of 256 choices. Enumerate the other bands. For each dual the choice of case and retained bands is deterministic. A dual vanishing on the observation kernel need not vanish separately by band.

If $v$ bands are retained with $D$ pivots and $A$ choices, the probability including all duals is at most
$$
 q^{256k+e-2048(16v-1)} A^D .
$$
Here the exponent comes from the raw tuple bound, enumerating $16(k-v)$ raw images and all $q^{256k}$ duals. [All nine margins](bounds.log) exceed 28,000 bits. Thus before the B1 measurements, any prescribed pattern of the twenty packed binary slots has mass at most $q^{-256k}$ on success of the rank test. It determines all $k$ reductions.

## Four final outputs

Work with a single $a\in[0,4)$ at a time. Vary the twenty binary slots $64a+[27,47)$ on the tape. Correct on $J_a$ to preserve as many T1 rows as possible using only big-ring linear operations within the first 256 addresses. In each field choose an independent subset of the early rows on $J_a$ and extend by independent pure late rows modulo them. Cancel their changes by a right inverse. The lost early constraints cost at most $1024(d_a^++d_a^-)$ scalars, since a global basis extending the restricted one suffices. The two remaining sets of unpreserved late constraints have the bounds in the table. T1 rows 60 through 65 and 109 always cost seven whole products. Combine field solutions by CRT. The residual T1 span is rotation-stable.

Now apply the B0 and T0 repairs outside the first 640 addresses. Inside this output $J_a$ uses only offsets 0–13 and 53–63. Their [multipliers](../unseen/argument.md#the-available-data) are known given T1 and earlier coins, translating the pullback by a fixed vector. On top of the residual T1 span the scalar cost is at most
$$
 P_*=e+255+2047+5\cdot511 .
$$
These are D0 and possibly A0, the first binary product on B0 bits, high coefficients of the L1 response product, and four ordinary B1 products plus D1. All other binary stages read addresses below 16. The variation starts at 16 or later. All maps in the count are known before the B1 reductions. After fixing these observations the entire source of block 29 is known.

| Comparison | $k$ | Late rank lost per sign | Early loss, big-row equivalents | Total unpaid big rows $u$ | $P_*$ |
|---|---:|---:|---:|---:|---:|
| Full, scalar repair and $G$ | 4 | 2 | 0 | 9 | 5,368 |
| Halves, CRT repair and relaxed $G$ | 4 | 2 | at most 2 | 11 | 7,415 |
| Halves, scalar repair and tagged | 3 | 1 | 0 | 8 | 5,368 |

For a full output the [binary list](../unseen/argument.md#step-3-the-binary-list) costs at most
$$
 4\big(q^{128}2^{P_*+2048u}+2q^{64}4^{P_*+1024u}\big)/q^{256k}<2^{-1548}
$$
on the first line. Its single-factor term uses rotation separation just for the residual T1 span. Adding one more whole row would make this estimate exceed one.

For a half, ask only that one of the coefficient ranges $[0,64)$ and $[64,128)$ of the output be uniform. Test each range separately. Any nonzero functional on one such range is active on **both** small factors. A single-factor functional has coefficient pairs $(x,\pm i x)$, with $i^2=-1$, and cannot be supported on one half by [halfDual](PartialRank.lean). Thus invert multiplication on the full ring and undo packing before choosing scalar bit pivots. There are at most $q^{64}$ duals per test. The bound is
$$
  8q^{64}2^{P_*+2048u}/q^{256k}.
$$
It is below $2^{-773}$ on the second line and $2^{-772}$ on the third. Each half is separately uniform on its final fiber. The [small example](controls.py) shows why this cannot imply uniformity of their concatenation. [Pricing](README.md#pricing-two-halves) uses only the separate marginals.
