# The quotient window on a Boolean face

[Joint calculation](joint.md) · [Checked addresses](faces.json) · [Geometry code](faces.py)

Use the [56-entry family](../placement/argument.md#honest-inputs) and the one-draw ideal measure. Write $q=2^{32}-99$, $K=\mathbb F_{q^4}$, $Q=q^4$. Before the L3 response, the S3 partials use a common independent endpoint in $K^9$. For exactly one coordinate fixed at 0 or 1 there are eight free axes. Use the unnormalized measure on the other axes, removing their regularity indicators for the individual upper bounds. A particular specified fixed coordinate and value has mass $1/Q$.

For S3 rows 1 and 2 we need a set of Boolean inputs spanning $K^{32}$ affinely on the active face. The [earlier clean triples](../coupling/rows.md#a-marginal-rank-argument-that-avoids-the-ordinary-quotients) suffice for row 2 whenever the face contains enough of them. The following mask unlocks part of the ordinary quotient interval in row 1.

## A linear map with a large interval of independent coordinates

Use $T=Y^{16}$, $N=Y^{2048}+1=T^{128}+1$. For an early S1 row $16\le r\le59$, the only nonzero input is at $2r$. Its value $A$ is a signed embedded L0 challenge with 41 nonzero coefficients, all on even $T$ powers. No other row contributes at that column. Let $C$ be the L1 challenge on this row, $Z=AC\bmod N$ and $U$ its big setup slot $2r$. The T1 contribution is $R=AU\bmod N$.

The L1 ordinary A quotient varies with $U$ by the map
$$
 U\longmapsto (ZU-CR)/N
$$
up to a global sign. Indeed the reductions of the two products agree. [The code](../independent/sources/akita-cpu-backend/src/opaque/witness_build/relation_quotient.rs#L319) subtracts their high halves, including the [challenge-times-image term](../independent/sources/akita-cpu-backend/src/opaque/witness_build/relation_quotient.rs#L139). Using the high half of $ZU$ alone would miss the correlated term.

Let $g=\gcd(Z,C)$ in $\mathbb F_q[T]$, $D_c=C/g$, $D_z=Z/g$, $d=\max(\deg D_z,\deg D_c)$ and $v=\operatorname{ord}_T g$. The challenge $C$ is a unit modulo $T^{128}+1$. Its integer resultant with that polynomial is nonzero by cyclotomic irreducibility, has absolute value at most $31^{64}$ by Hadamard, and a shared factor modulo $q$ would make it divisible by $q^{64}$ since the order of $q$ modulo 256 is 64. The latter divisibility follows by lifting a full-rank change of basis for the 64-dimensional kernel modulo $q$ and factoring $q$ out of each vanishing column. This proves the unit assertion and allows cancellation of $g$ modulo $N$. Coprimality of the divided pair survives substitution $T=Y^{16}$ by Bézout.

The kernel is exactly $U=D_c V$ with $\deg_Y V<2048-16d$. Necessity follows from $D_z U=D_c R$ as polynomials, and sufficiency follows because $AD_c\equiv D_z\bmod N$ and $D_z V$ has degree below 2048, so it is $R$. Hence the image dimension is $16d$. Every output is divisible by $g$ and after division has $Y$ degree below $16d$. The image is precisely $g\cdot\mathbb F_q[Y]_{<16d}$. Its coordinates in $[16v,16(v+d))$ are free by triangularity at the first nonzero coefficient of $g$.

When $d\ge63$ and $v\le16$, take $k=\lceil v/8\rceil$ in $\{0,1,2\}$. The interval contains all 896 scalar coordinates in $[128k,128(k+7))$ since $8k-v\le7$. Only this projection is needed.

## Why a reserve slot works

Fix the root and the L0 challenges. Each reserve uses a separate [unfiltered L1 draw](../refs/stream.rs#L10) with 31 independent signs and one of $2^{98}$ support ranks. If $d<63$, the reduced fraction $D_z/D_c$ congruent to $A$ is unique with monic denominator. Cross multiplication of two such pairs has degree at most 124 and vanishes modulo $T^{128}+1$. Reduced pairs must therefore coincide. This is a statement for each fixed $A$, regardless of the random draw of $C$.

Its denominator cannot be a monomial. Negacyclic shifts keep 41 positions all of one parity, while an interval of length 63 holds at most 32 of them. Thus if this event is possible the fixed denominator has a nonzero root $\beta$ in a finite extension. Every failing $C$ satisfies $C(\beta)=0$. After fixing the support, choose an $\mathbb F_q$-linear functional nonzero on all 31 relevant $\beta^i$ by avoiding 31 proper hyperplanes. Writing $a_i\ne0$ for the resulting scalars, Fourier inversion and Hölder yield
$$
 \Pr\!\left[\sum_i\pm a_i=0\right]\le
 \frac1q\sum_{j=0}^{q-1}|\cos(2\pi j/q)|^{31}
 \le \binom{30}{15}2^{-30}.
$$
Multiplication by any $a_i$ permutes frequencies. The second step uses the even power 30 and $q>30$. Separately $v>16$ requires missing the first 17 support positions, with probability at most $\binom{111}{31}/2^{98}$.

Take all $r$ in 16 through 59 with $(15808+128r)\bmod1024$ in $\{448,576,704,832\}$. There are 24. The draws are independent even when two root assignments use the same L0 challenge, as we fixed those earlier challenges. The chance that no slot works is at most
$$
 \left[\binom{30}{15}2^{-30}+\binom{111}{31}2^{-98}\right]^{24}<2^{-64}.
$$
Choose the first working slot using only coins. This test is in the one-draw experiment before charging early selection. We do not assume independent accepted masks after selection.

## Restoring the low-vector law

The setup slot $2r$ is at least 32, below 120, avoids the active T0 reads, and touches neither the active B0 products nor the first F0 prefix. Varying it fixes S1, Z1, E1, later T1 products and the consistency quotient. Its own 128 T1 small slots have columns above 340 by construction. On the marginal used for this span test we retain no other A1 coefficients and no B1 or D1 quotients. The chosen row-1 responses only use the S2 positions
$$
 171\le j\le340,\qquad j<224\quad\text{or}\quad k\le j\bmod16<k+7.
$$
In block 29 the ordinary A1 quotient starts at column 224. Its eight [physical digit planes](../independent/sources/akita-params/src/witness.rs#L414) each have 16 small columns. The projection therefore fixes every needed A1 digit simultaneously. The later ordinary quotients begin at 352 and cannot enter. The other blocks in these positions are fixed or read earlier T1 groups. See the [tail geometry](../row4/rank.md#what-the-row-reads).

First integrate the reserve slot at fixed other setup. Its projection is uniform over the whole window, regardless of the translation from all other products. Replace the projected values by this independent uniform vector. Only then vary T1 rows 37, 38 and 39 feeding S2 block 20 in the chosen interval. Their groups meet no reserve and no other selected position outside block 20. At each of their distinct slots the S1 multiplier is a unit by the [earlier shortness argument](../placement/argument.md#honest-inputs). All other selected response offsets stay fixed. Compare the three T1 digit strings to independent balanced digits at cost $(2^{32}/q)^{3\cdot2048}<1.001$. This order is specific to measuring a span failure on the original marginal. The quotient projection is never assumed fresh after revealing the earlier setup leaf.

The active low vertex is column $3j\bmod512$ in its S3 row. [Enumeration](faces.json) leaves at least 38 in row 1 for every specified loss and window. Row 2 uses the [previous marginal on 432 through 511](../coupling/rows.md) and retains at least 37 for all losses except coordinate 8 fixed to zero. In that case all 80 disappear and the energy calculation caps row 2. The earlier odd-slot failure is below $2^{-246}$ including the opening observation.

In the independent digit comparisons, each low vector has the earlier even-shift law. Its chance of lying in a fixed affine space of $K$-dimension $j<32$ is at most $2^{-12(32-j)}$. The [stall count](../coupling/rows.md) gives failure $L(m)=2^{-12(m-32)}\prod_{k=1}^{32}(1-2^{-12k})^{-1}$ on $m$ samples. With the independent specified loss and the early cost, charge
$$
 1.009(18/Q)[1.001(L(38)+L(37))+2^{-61}]
$$
before the L3 nonce. The last term covers both setup exceptions. Once a face spans, a nontrivial character of its multilinear extension has some nonzero derivative of degree at most seven in the other axes. Averaging that axis and using the Schwartz-Zippel bound gives bias at most $7/Q$, so the [earlier moment bound](../coupling/rows.md#an-endpoint-test-valid-for-every-full-span-row) at $8/Q$ still applies. This is done separately for each row.
