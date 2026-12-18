# Four response blocks with the nonlinear suffix

## Experiment

Use the [direct fp32 profile and ideal experiment](../overlap/argument.md#statement-and-scope) with the [corrected radices](../reference/model.py). Fix the admitted root and ordinary query before setup and the honest coins. Write $J$ for reaching L3. The final bounds average over a **single** paged setup tape with repeated addresses identified and fresh independent proposal draws at distinct labels. They concern joint events with $J$. They do not give conditional bounds at every reached transcript or a result about a seeded implementation.

Start with one proposal per earlier level. Fix the L0 masks, requiring a passing response when using its digit representation, and the independent coins other than one specified L1 mask. For upper bounds keep the L1 response passing where needed, and drop later stops. Restore [first-passing draws](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once. There is no extra protocol draw.

Use $q=2^{32}-99$, $F=\mathbb F_q$, $R_n=F[X]/(X^n+1)$. In the [setup layout](../retained/argument.md#one-block-at-a-time), $T_0=MU$ for the root digit matrix $M$ of size $1024\times2560$ over $R_{2048}$. Each output $T_2[b,a]$ is the sum of products of the 1,024 small entries of block $b$ of $S_2$ with the small pieces of big tape entries $64a$ through $64a+63$. Products in this sum use $R_{128}$. All indices start at zero.

## Tests on the root

Let $L=\{1408,\ldots,2559\}$. A column is repairable when it is in the span of the columns on $L$ **over $F$**, retaining all polynomial coefficients. For each output row $a=0,\ldots,9$ require repairability on
$$
        H_a=64a+\{32,\ldots,63\}.
$$
For each $(b,a)$ with $6\le b\le9$, choose one of the following two tests before setup. One may also use any subset of $H_a$ made of whole big entries and require repairability only on that subset. Use that same subset throughout its test.

1. **Fresh image.** Put $I_a=\{128d+\lfloor u/11\rfloor:0\le d<8,\ u\in H_a\}$. Require $T_0[i]$ to be uniform conditional on $(T_0[k])_{k\in I_a}$. Equivalently adjoining row $i$ of $M$ increases rank by one in each of the two degree-1,024 field factors. One proves this by projecting the uniform tape to both CRT factors and counting fibers. No independence among the rows of $I_a$ is required.
2. **Repeated inputs.** For each $s=\lfloor u/11\rfloor$ in the test choose $59\le s'<128$ with all eleven columns $11s',\ldots,11s'+10$ repairable. Require $M[128d+s,:]=M[128d+s',:]$ for every band $0\le d<8$. Only marginal uniformity of $T_0[i]$ is needed. A single nonzero short entry in its row suffices by [the unit property](../retained/argument.md#scope).

In either case choose an $i$ whose eleven slots beginning at $16768+11i$ in $S_1$ contain at least eight slots $256r+j$ in a single row $r<109$ with both $64a+3j-64b$ and $64a+3j+1-64b$ in $H_a$. These two addresses multiply the low and middle planes of the same response. [twoPlanes](Ordinary.lean) checks the full-strip arithmetic. For full strips the following choices work geometrically in all ten output rows. The respective test of uniformity still applies.

| Block $b$ | Anchor $i$ | Row $r$ | Positions $j$ | Slots |
|---:|---:|---:|---|---:|
| 6 | 862 | 102 | 139–148 | 10 |
| 7 | 864 | 102 | 160–170 | 11 |
| 8 | 959 | 106 | 182–191 | 10 |
| 9 | 961 | 106 | 203–212 | 10 |

The [layout checker](layout.py) checks these from both ends. Each index $i\bmod128$ is at least 59, whereas the observed positions are below 59. Distinct indices alone would not imply fresh images.

## Which observations matter

Expose $T_0$, then the ordinary B0 and D0 products, the ordinary L0 response relation and the two stages of binary products as in [the earlier observation order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). This fixes the whole $S_1$, including its nonlinear suffix. With the masks fixed it fixes the source for $b$. The response is determined by these data, so the L1 response pass condition is fixed on the resulting uniform affine fiber. Other stops are unnecessary. No T1 products are exposed for this proof.

A loss of joint rank in the ten outputs yields a nonzero tuple of output functionals whose pullback belongs to the earlier observation space. Select an active row $a$. Vary its entries on $H_a$ freely. Repair them on $L$ using the fixed scalar column identities. These variations preserve $T_0$ and the ordinary L0 response relation, including the unreduced high coefficients, by [coefficientwise cancellation](../residual/late.md#obtaining-directions-that-preserve-all-the-other-required-observations). They miss the binary products, which read addresses below 32. The repair on $L$ touches neither the targets nor B0 or D0.

* In the fresh case the remaining observations on these variations are the eight width-256 B0 products and D0. On big address $u$ their eight pieces read positions $\lfloor(8u+k)/88\rfloor=\lfloor u/11\rfloor$, $0\le k<8$. Their multipliers depend only on the displayed $I_a$ and the fixed query.
* In the repeated case add the opposite change at $11s'+(u\bmod11)$ and repair both on $L$. These extra addresses start at 649. Piece offsets and digits agree exactly, so every B0 change cancels. Several corrections can add at one address. Only D0 remains, with fixed multipliers equal to differences of opening pieces. Its values can be arbitrary.

All other target rows vanish on the variations. For the chosen row the possible pullbacks lie in the dual image of one map $f$ of ordinary polynomial products of output dimension at most $d=9\cdot511=4599$ or $d=511$, respectively. The **space** depends only on the information in the test, even though the actual observations used to fix the source reveal much more. This distinction permits averaging over the anchor before conditioning on the whole suffix.

## Half dimension for ordinary products

Write each input of width 256 as two consecutive width-128 pieces. In both pieces let $l$ insert arbitrary coefficients at indices 0 through 63, and let $r$ insert the same input 64 places later. Their ranges together span the variation space. The products satisfy
$$
                     f r = X^{64} f l
$$
as ordinary polynomial tuples. The highest possible degree on the right is 510. Multiplication by $X^{64}$ is injective and so is multiplication by $X^{64}-\sigma$ for either small CRT sign. Therefore $f l$, $f r$ and $f(r-\sigma l)$ have equal rank $k$ and $\operatorname{rank} f\le 2k$.

A pullback on a single small factor pairs coefficients as $(x,\sigma x)$ with $\sigma^2=-1$. This says it vanishes on $r-\sigma l$. On $\operatorname{im} f^*$ the restriction along $r-\sigma l$ has rank $k$ by transposition. Its kernel thus has dimension $\operatorname{rank} f-k\le\lfloor d/2\rfloor$. See [dualCost, pairedCost and productHalf](Ordinary.lean). This proof uses the ordinary product identity. Arbitrary extra observations do not inherit this estimate. The [small finite tests](controls.py) include a cyclic wrap for which it fails.

## A list and two masks

For a fixed nonzero output functional, multiplication and unpacking recover the source on the strip if both factors are active. If only one is active, each transformed projected coordinate identifies a pair of digits. See the [packing proof](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank). Pivot counting on the two grids gives an upper bound on the number of possible restricted source patterns, including zero,
$$
  N(d)=q^{128}16^d+2q^{64}256^{\lfloor d/2\rfloor},
  \qquad N(4599)<2^{22493}.
$$
This list is independent of the L1 masks. In the fresh case fix only the values on $I_a$ to determine it. In the repeated case the list is fixed without any T0 value.

Use two hypothetical draws of mask $m_r$ on one tape with all other masks fixed. The same unknown additive offset, including row 109, occurs in both responses. A pair of list patterns for two distinct masks uniquely determines the anchor slots. Indeed if two possibilities $x,y$ for one stride-16 lane give the same pair with respective offsets $u,v$, subtract the congruences. In $\mathbb Z[Y]/(Y^{128}+1)$ with $\pi=1+Y$ we obtain
$$
    \pi^{1024}\mid(m-m')(x-y).
$$
The two visible planes determine the response modulo 256. Two distinct signed masks differ modulo 32, hence $\pi^{640}\nmid m-m'$. By [the prime and ramification argument](../foldlaw/argument.md#why-the-low-digits-suffice) and [twoMasks](Ordinary.lean), $\pi^{384}\mid x-y$, that is, equality modulo eight. The input coefficients are in $[-4,3]$, so they agree. This reasoning does not require the common offset to be independent of the anchor. Integer arithmetic suffices since the absolute response is at most $110\cdot31\cdot4<q/2$.

The $h\ge8$ slots specify $8h$ of the 88 planes of a uniform image, each plane of length 256. Filling all remaining planes costs at most $8^{256(88-8h)}$ possibilities. In either test the probability of a pair of hits with distinct masks is at most
$$
        N(d)^2\,8^{256(88-8h)}/q^{2048}<2^{-260}.
$$
Let $p(U)$ be the probability of a single list hit with a passing response at fixed tape. Out of $2^{129}$ equally likely mask choices, equal masks contribute exactly $2^{-129}p(U)$ to the two-hit probability. The [second moment comparison](Ordinary.lean) gives $\mathbb E p\le2^{-129}+2^{-130}$. The [integer checks](layout.log) union over 40 active-row choices for a total exception below $2^{-123}$ before first-passing transfer. On good fibers each of the four ten-tuples separately is uniform. The proof requires no independence between blocks.
