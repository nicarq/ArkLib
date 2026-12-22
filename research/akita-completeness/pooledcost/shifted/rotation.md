# Shifting the ordinary observations

Keep the original shared U and the [fixed earlier data](../box/comparison.md). Let $\Delta$ be the sum of the two root rank deficits. We can substitute all eight ordinary B0 products for any one of the response outputs in blocks 6–9 and the opening outputs in blocks 15 and 29 through $\Delta=8$. In particular block 15 needs no guessed evaluation. The following is a rank calculation on variations of the original tape.

## The common evaluation map

Use [the two bases with k common omissions](../deficit/pairs.md#the-choice-of-bases). Exclude every address after the first 1,408, the H protected addresses below and the eleven addresses for each residue containing a common omission. If necessary exclude further whole addresses so that exactly $n=1408-H-11k$ remain.

| Block | H | Fixed products besides $T_0$ | Ordinary observations |
|---|---:|---|---|
| 6 | 64 | none | A0 |
| 7 through 9 | 96 | none | D0 |
| 15 | 96 | first five T1 | A0 and D0 |
| 29 | 34 | none | A0 and D0 |

Use [the earlier choices](../deficit/comparison.md#ordinary-products-in-the-response-and-last-blocks), including the two actual target addresses for block 29. For block 15 take the first 32 and the 64 target addresses as in [the projection argument](../openings/projection.md). Let $K_0$ be the subspace supported on the allowed addresses preserving the fixed products in the table and all of $T_0$. It is invariant under simultaneous big negacyclic shift S by one, by linearity over the big ring. The five extra products have setup-independent multipliers. With $p=10$ for these and zero otherwise, the dimension of $K_0$ in base scalars is at least $1024s$ where
$$
 s=2n-(2048-\Delta)-p.
$$
Write K for its intersection with the kernels of the listed ordinary observations. For $\theta$ in the base field or infinity, let $R_\theta$ be the rank of the [chunk evaluation map](../openings/projection.md#the-linear-space-before-the-ordinary-measurements) $P_\theta$ on K.

Impose the ordinary observations on $S^j U$ for **all** $0\le j<256$ within $K_0$, forming L. Write $a,d$ for the indicators of A0 and D0 respectively. Then
$$
 \dim L\ge 1024s - a(2047+255n)-d\cdot256\cdot511.            \tag{1}
$$
Indeed each D0 costs at most 511. For A0 use [the full polynomial identity](../../fifteen/argument.md#exposing-just-the-data-needed-by-this-block) on $K_0$. There it equals $-\sum_i Z_i U_i$ as an ordinary polynomial, since the $T_0$ variations vanish, and costs at most 2,047 scalar observations. Each $Z_i$ is fixed. With $u_i$ the last coefficient of the big entry $U_i$,
$$
 A0(SU)=X\,A0(U)+(X^{2048}+1)\sum_i u_i Z_i.
$$
After the first measurement, each later one therefore costs at most n more scalars. We have fixed the tail to zero on the **variations** to get this count.

The 256 maps $P_\theta S^j$ together are injective on the allowed tape. They inspect every sliding chunk of length 256, with anti-periodic wrap. At infinity this reads each coefficient once up to sign. At a finite point let the anti-periodic entries be $v_i$. If every sum $s_i=\sum_{t=0}^{255}\theta^t v_{i+t}$ is zero, then
$$
 0=s_i-\theta s_{i+1}=v_i-\theta^{256}v_{i+256}.
$$
Iterate eight times to get $(1+\theta^{2048})v_i=0$. No base-field element is a root, since such an element would have order 4,096 and $q\equiv5\bmod 8$. Thus each $v_i=0$. For each j, $S^j L\subseteq K$, so the rank of the combined maps on L is at most $256R_\theta$. By (1)
$$
 R_\theta\ge r=4s-511d-a\left\lfloor(2047+255n)/256\right\rfloor.
$$
This estimate applies to a single draw on the shared setup. Shifts are used only to prove the dimension inequality.

## Surjectivity of the B0 comparison

Two distinct evaluations still have joint rank at least $8s-2047a-511d$ by [the independent formal coordinates](../openings/projection.md#the-linear-space-before-the-ordinary-measurements). Set $t=\lfloor(8s-2047a-511d)/2\rfloor$. Only one point can have rank below t. By [the paired-digit comparison](../deficit/pairs.md#one-common-evaluation-in-block-29) the common-point failure term is at most
$$
 2\,\frac{q^8-1}{q-1}
 \left((63/100)2^{22}\right)^{4(\Delta-2k)}
 \left(4^{-r}+(q+1)4^{-t}\right).
$$
The choice of offsets in that calculation works on every fixed variation space here. In the higher-rank and distinct-point cases exclude **all** missed residues, using $n=1408-H-11\Delta$ and $s=2n-(2048-\Delta)-p$. Put $D=2047a+511d$. The other terms are bounded as before by
$$
 4 q^{16}4^{D-8s}+4\sum_{j=2}^{\infty} q^{16j}4^{D-4js}.
$$
The dimension lower bound with all missed residues excluded decreases with $\Delta$, so we may use the cap there.

The [exact calculation](rotation.py) enumerates every pair $(\Delta,k)$ for the first term. The table gives the [raw failure exponents](rotation.log) per output. On success perform [the original affine substitution](../strips/repair.md#two-uses-of-the-same-calculation), only after the two applications of Cauchy for block 29.

| Block | $\Delta\le5$ | $\Delta\le8$ |
|---|---:|---:|
| 6 | 1816 | 1584 |
| 7 through 9 | 2963 | 2721 |
| 15 | 266 | 34 |
| 29 | 1214 | 982 |

For block 15 use the **no special evaluation** case of [the opening comparison](../openings/opening.md). Pay at most $11774+764+1024\Delta$ in native codimension. For 192 bundles, the quotas 184 and 216 suffice at the two caps. The multiplier exponents in the [log](rotation.log) are 108 and 102 respectively. With the $3\mathbb E G+480q^{-16}$ charge these imply bias bounds $2^{-106}$ and $2^{-100}$. The raw failure costs in the table remain separate. Block 14 continues to use its local rank calculation.
