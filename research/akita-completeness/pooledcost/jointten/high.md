# Six outputs with high setup addresses

Use the [same shared ideal setup](../../historymass/README.md#experiment), one raw proposal at each of L0 and L1 and the [first-success comparison](../guards.md). Write $F=\mathbb F_q$, $q=2^{32}-99$, $R_n=F[X]/(X^n+1)$. Assume all rows of the native matrix M are active and deleting its first 640 big columns lowers the two large-field ranks by at most two in sum. The calculation below compares the six targets 4–9 of block 29 **jointly** to 768 uniform field words. It needs no extra hypothesis on the ordinary products, the early readout rank or the other four targets.

## Which observations fix the source

Use [the six radix-eight response slots](../../reference/model.py#L41) and [the full A0 calculation](../../reference/profiles.cpp#L60). The sparse fixture in [history.hpp](../../moving/history.hpp#L111) supplies the placement and order only. Its example uses radix 128 and omits general quotient values.

Fix the independent coins through a passing L0 proposal. Write U for the 2,560 setup entries of width 2,048. First observe $T_0=MU$. On its fiber the projection of the variations to the first 640 big entries has codimension at most 2,048. In each large component a projected change is allowed just when the image change can be canceled on the tail. This is [the deletion calculation](../pairgrid/rows.md#how-many-equations-concern-one-target).

Write L for addresses $[32,256)$ and H for $[256,640)$. Observe [the ordinary A0, B0 and D0 products](../strips/repair.md) and the first 32 setup entries. Their maps were fixed by $T_0$ and the early coins. Their answers fix $S_1$ including both binary chains. Project the affine fiber to $L\times H$ with direction V. Setting the first 32 changes to zero and removing those coordinates cannot increase the codimension, so
$$
 \operatorname{codim} V\le 2048+2047+9\cdot511=8694 .
$$
The directions are already known before these answers. The conditional law on any such projection is uniform since every fiber of the projection has the same size.

Define $W=\pi_L V$, $H_0=\{x:(0,x)\in V\}$, $D=H_0^\perp$ in the dual of H, and $h=\dim D$. Then $\operatorname{codim}W\le8694-h$ by rank-nullity. Exposing L on this fiber leaves exactly $H_0$ as the available high directions. Fix the L1 masks and point as well. This fixes every multiplier in block 29. By [the actual response and opening order](../../moving/history.hpp#L160), T1 and A1 use entries below 256, B1 below 224, D1 below 220 and the binary chains below 32. When removing a guard use the [extension of the last block](../box/comparison.md#the-part-depending-on-both-draws), which keeps all ring operations without testing the width of an unused response encoding.

We need two readouts from $T_1$,
$$
 Y=T_1[108]_{[1024,2048)},\qquad Z=T_1[109].
$$
In each of the six bands, offsets 0–3 multiply the complete encoding of Y, and offsets 4–11 that of Z. In fact the first small index of the T1 digits is 15,808. Thus block 29 starts at scalar offset $(29\cdot1024-15808)128/8=108\cdot2048+1024$ before the radix-sixteen encoding. See [the placement check](bit_rank.log).

## One uniform reduction among the eight bands

Let R be the sum of the ranks of M over its two large components, and $R_b$ the corresponding sum on the 128 labels of band b. Choose a band of maximal $R_b$ before setup. We have $R\le 8R_b$ by subadditivity and $R_b\ge2$ by the [unit property of short nonzero entries](../../retained/argument.md#scope).

We claim that before the ordinary observations, given $T_0$, the reduction in $R_{256}$ of this one B0 product is uniform except on a set of $T_0$ of raw mass below $2^{-8190}$. If the reduction fails to be onto, a nonzero functional on its 256 coordinates pulls back to the native dual. Restrict that dual to the first 1,408 addresses. It has dimension at most $1024R$, is fixed before setup and is invariant under simultaneous big negacyclic shifts. Fix the functional.

* With both width-256 components active, multiplication into the functional is invertible on each chunk. Scalar pivots after inversion leave at most $8^{1024R}$ possible arrays of short digits.
* With one component active the pullback is in the paired subspace at distance 128, with ratio $\sigma$ satisfying $\sigma^2=-1$. Its shift by 128 is disjoint from it. Indeed an element in both would continue the same ratio around every big entry, giving $\sigma^{16}=1$ in conflict with antiperiodicity unless the entry vanishes. By the [shift argument](../pairgrid/rows.md#how-many-equations-concern-one-target) at most $512R$ dimensions remain. Invert multiplication on the active component. Each scalar pivot determines two radix-eight digits by $2\cdot7^2<q$. This gives at most $64^{512R}=8^{1024R}$ arrays.

There is no packing at this stage. The array has 88 chunks of 256 digits per label and recovers the chosen band of $T_0$ exactly by [digit recomposition](../../law/prefix.hpp#L11). Each specified band has mass at most $q^{-1024R_b}$. Thus the union over nonzero functionals costs at most
$$
 q^{256}8^{1024R}q^{-1024R_b}<2^{-8190}.
$$
Here $32\cdot256+3072R+8192\le32768R_b$ by [BitFiber.band](../pool/modules/BitFiber.lean), and $(2^{32}/q)^{1024R_b}<2$ since $R_b\le256$. This proves the claim. It gives no joint law for the eight reductions.

## The rank left by the ordinary observations

Before the ordinary observations and before fixing the first 32 entries, Y is uniform given $T_0$ except on raw mass at most $8^{4096}/q^{2048}$. Choose one large component. Failure of the row-108 product to vary on this component puts its multiplier, padded through address 639, in the annihilator of the projected native directions in that component. This is a fixed space of dimension at most two over the large field. On the eleven slots of one complete label in the row, two pivot entries suffice. Each projected entry determines the short preimage by $2\cdot7^2<q$ at distance 1,024. The resulting at most $8^{4096}$ tuples determine the entire native product of that label. This product is uniform on $q^{2048}$ values by activity. A nonzero component rank allows arbitrary changes with the other component held fixed, and the projection of either single-component ideal to the last half is bijective.

The [layout check](bit_rank.py) also finds complete labels in slots 195–255 of row 108 and slots 32–127 of row 109. Choose one in each. Except on additional mass at most $2/q^{2048}$ each has a nonzero native slot, a unit by shortness. Thus Y is onto as a linear map on L before restriction to W, and row 109 has no entries after slot 194.

Let y be the rank of Y on W. Use arbitrary variations on the 31 slots $K=[153,184)$ and correct Y by a linear map to that one nonzero slot above 194. This gives a graph S isomorphic to $R_{2048}^{31}$ inside $\ker Y$ on L. On this graph Z changes only through its multipliers on K. Both S and $N=S\cap W$ are fixed given $T_0$ and the earlier coins. The codimension t of N in S satisfies
$$
 t\le\operatorname{codim}_{\ker Y}(W\cap\ker Y)
 \le 8694-h-(1024-y)=7670-h+y .
$$
This is [BitFiber.correction](../pool/modules/BitFiber.lean).

By [the order of the suffix](../../moving/history.hpp#L139) the binary array of the eight B0 reductions begins in row 109 at scalar offset $128\cdot2048+50688$, inside slot 152. Slot $153+j$ for $0\le j<31$ contains 256 entries of plane j from each of bands 2–7 followed by the same number from plane $j+1$ of bands 0 and 1. Entries are [negative bits of canonical negated field elements](../../law/prefix.hpp#L25). The 31 slots determine 31 bits of every word of the chosen band. Projection to either large component of each slot is injective on this bit alphabet by the same short-pair test. For every **fixed** sequence of 31 projected slots in a specified component the probability given a good $T_0$ is at most
$$
 (2/q)^{256}.
$$
Each of the 256 uniform words has at most two completions. This count precedes the observation of any ordinary value or the first 32 entries.

## Predicting projected slots

Identify the F-dual of each large field E with E by a fixed nonzero scalar functional on products. View N in the graph coordinates. Split its t-dimensional annihilator by taking the projection $D_+$ to the first large component and the second-component part $D_-$ of the kernel of that projection. Their dimensions $t_+,t_-$ add to t. For each sign take the actual projected K-slot vector $a=(a_j)_{j<31}$ of the row-109 multiplier. Define
$$
 \ell_\eta=\dim_F\{\lambda\in E:(\lambda a_j)_{j<31}\in D_\eta\}.
$$
The rank loss of Z on N is at most $\ell_++\ell_-$. Apply the same projection and kernel split to the set of dual pairs whose Z pullback belongs to $N^\perp$. Its projection is contained in the first space of possible multipliers, and with the first multiplier zero the second belongs to the second space. This includes a zero vector a.

Fix one sign. Project $D_\eta$ to successively longer prefixes. Write $e_j$ for the dimension gained on adding j, so $\sum_j e_j=t_\eta$. Let k denote the dimension of the possible $\lambda$ satisfying membership on the prefix so far. It starts at 1,024, never increases and ends at $\ell=\ell_\eta$.

Predict zero up to and including the first nonzero slot. After that, predict the slot in the projected bit alphabet giving the largest next dimension, with a fixed tie rule. The predictor uses only preceding slots, the fixed space and the index. If two distinct next values give dimensions $k'$ and $k''$, then
$$
 k'+k''\le k+e_j .
$$
Both subspaces lie in the previous space. On the intersection multiply by the difference of the two slot values. This injects the intersection into the kernel of forgetting slot j, of dimension $e_j$. See [BitFiber.ambiguity](../pool/modules/BitFiber.lean).

At the first nonzero slot $k'\le e_j$ by multiplication into the same kernel. Each later prediction error implies $2k'\le k+e_j$, hence $k'+\ell\le k+e_j$. At the remaining positions $k'\le k$. Summing gives $f\ell\le t_\eta$ where f counts all errors including the initial nonzero slot. For the zero sequence $f=0$. These implications use [BitFiber.trace and sparse](../pool/modules/BitFiber.lean).

If $4\ell>t_\eta$, at most three errors determine the sequence. Replay the deterministic predictor with the error positions and actual values. There are at most
$$
 C=\sum_{j=0}^3{31\choose j}2^{2048j}\le 2^{31+3\cdot2048}
$$
possibilities per sign, since each projected slot alphabet has at most $2^{2048}$ elements. The looser count is [BitFiber.encode](../pool/modules/BitFiber.lean). The spaces used to decode these arrays are known before any bit values. Thus both signs together cost at most $2C(2/q)^{256}$, even with arbitrary dependence between the bands.

## Counting failures on the high addresses

Observe the ordinary products and first 32 entries. The preceding tests are measurable by now. On the surviving fibers $4(\ell_++\ell_-)\le t$. For the rank r of $(Y,Z)$ on W,
$$
 r\ge y+2048-\ell_+-\ell_-,
 \qquad 4r\ge522+h+3y.
$$
Indeed N preserves Y, and the second bound uses $t\le7670-h+y$. In particular $32r\ge2048+8h+2128$ by [BitFiber.recovery](../pool/modules/BitFiber.lean).

Next expose L. A nonzero relation among the six outputs on $H_0$ has pullback in D. Choose an active target and restrict to its first twelve addresses. The allowed space has dimension at most h, fixed before the values of Y and Z on the preceding fiber. Only the multiplier at this target appears in the restriction.

* For one active small component, use the [paired packing identity](../centered/rows.md#observations-and-dual-spaces). With the functional fixed, invert multiplication on this component and take pivots in the projected logical space. Each pivot has at most 256 values and determines both digits by $2\cdot15^2<q$. A full pattern recovers Y and Z. On the earlier fiber any such pair has mass at most $q^{-r}$. The bound per target, counting both signs, is $2q^{64}256^h q^{-r}<2^{-2126}$.
* For both active small components the full inverse gives at most $16^h$ patterns for each multiplier. At $h>1000$ use $q^{128}16^h q^{-r}$. At $h\le1000$ restrict to the first four addresses instead. The projected D and the choice of branch are already fixed given $T_0$ and the early coins. Use Y's uniform law **before** observing the ordinary values, giving $q^{128}16^{1000}q^{-1024}$ outside the earlier native exception. The sum of both estimates is below $2^{-4000}$.

These are per-target counts. No other target's functional needs enumeration. After removing all these exceptions the six-output map on the high directions has full rank. Translation on each remaining affine fiber gives the joint uniform law. [The exact check](bit_rank.py) bounds the selected loss of all removed sets together by $2^{-1778}$, or $2^{-1759}$ with the looser encoding count. For every nonnegative test on this group, remove unrelated restrictions and apply the comparison at factor 1.000421. To use the independent digit grid multiply also by $q/(q-99\cdot768)$ or the larger 1,280-word factor. This argument does not condition any other group's comparison on the good leaves here.
