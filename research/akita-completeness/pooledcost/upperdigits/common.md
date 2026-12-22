# Ordinary openings and the last image block

Use the [original shared setup](../../historymass/README.md#experiment) with one raw proposal at each early level as in [the earlier argument](../coverage/last.md). Fix the admitted input, ordinary query and setup-independent data through an L0 pass. The L0 stage-two point for the L1 opening remains fresh. These comparisons hold through $\Delta=40$ on the unchanged 73,231-byte schedule. They give marginal estimates before first-success transport.

## All ordinary coordinates

For blocks 6–9, 15 and 29 use the [same protected addresses and fixed products](../shifted/rotation.md#the-common-evaluation-map). It suffices in all cases to protect at most 96 big addresses, keep the first five T1 products and impose both ordinary observations A0 and D0. Take the union of the first 32 addresses and the target where needed. In block 29 the two addresses in the table suffice. The T1 multipliers on the five early rows are fixed. Keep the [bases maximizing common omissions](../deficit/pairs.md#the-choice-of-bases) with k labels missed in both factors. Exclude eleven addresses per residue containing a common omission. These are the 88 consecutive width-256 chunks for that residue in all eight bands. Exclude extra whole addresses as necessary to leave $n=1408-96-11k$ available. Set all variations elsewhere to zero.

Let $K_0$ be the variations on these addresses preserving $T_0$ and those five T1 products. It is invariant under the simultaneous big negacyclic shift X and has scalar dimension at least $1024s$, where
$$
 s=2n-(2048-\Delta)-10=566+\Delta-22k.
$$
Let K also keep A0 and D0. This costs at most $2047+511=2558$. On $K_0$ the [A0 identity](../shifted/rotation.md#the-common-evaluation-map) leaves the negative of a sum of ordinary products with the fixed L0 response. Its reduction is zero, so fixing the high part is equivalent to vanishing of that **whole ordinary polynomial** on a variation. D0 is already taken as a whole ordinary product sum at width 256.

Consider a nonzero tuple of the eight B0 functionals. Choose just one band of largest Hankel rank h. Let T apply this same matrix to every width-256 chunk of a variation. We claim
$$
 \dim T(K)\ge h\dim K/256\ge h(4s-10).                         \tag{1}
$$
Write $S(i)$ for the vectors in K whose chunks all have degree below i. For $i<256$, multiplication by X carries $S(i)$ into $S(i+1)$ without any chunk or address wrap. The zero ordinary observations are multiplied by X as ordinary polynomials. The induced shift from $S(i)/S(i-1)$ to $S(i+1)/S(i)$ is injective by the last possible coefficient in each chunk. Thus the dimension increments are nondecreasing.

When $h<256$, the [Hankel argument](../strips/repair.md#counting-actual-digit-solutions) provides a nonzero polynomial P of degree at most h whose shifts through $510-h$ annihilate the dual sequence. All products $P f$ with $\deg f<256-h$ belong to the matrix kernel. They have its full dimension, so they exhaust it. For a variation in $\ker T\cap K$, divide each chunk by P. The resulting variation u satisfies $Pu=v$ also in the big ring. That P is a unit there follows from the factor degrees 1024, so $u\in K_0$. Moreover the ordinary observations of v equal P times those of u without reduction. Both observations of u vanish. Thus $u\in S(256-h)$. This proves (1) by [TruncatedChunks.projected](../pool/modules/TruncatedChunks.lean). At $h=256$ it follows from injectivity.

By transposition (1) bounds the rank of the formal digit test in this band for vanishing of the tuple on K. The actual formal map also includes the other bands. All eight bands have independently indexed formal digits on every available chunk. There are no variables from a doubly missed label on those chunks.

Let $R$ denote that full formal rank, $P_0=(63/100)2^{22}$ and $S=\Delta-2k$. Project away the full span of the singly omitted variables of rank u. On the good labels the [digit pivot count](../strips/repair.md#counting-actual-digit-solutions) costs $2\cdot4^{-(R-u)}$. Conditional on the good words, each singly omitted label has the [independent pairs](../deficit/pairs.md) at distance 1024. For each such label choose a basis of at most h column offsets of its band's matrix, using those offsets on all 88 layers. All contributions of that label are spanned after restriction, since each individual chunk uses that matrix. Keep the corresponding at most $4h$ word pairs on the label and freeze other pairs. Exposing these remaining pairs in order and projecting out the later ones, the rank increments total u. A rank t constraint on one pair costs at most $P_0\,4^{-t}$ on the actual paired law. Thus each tuple costs at most $2\cdot4^{-R}P_0^{4hS}$.

The [same sequence count](../strips/repair.md#counting-actual-digit-solutions) gives at most $2q^{16h}$ tuples of maximum rank h. Summing the geometric series with $v=q^{16}4^{-(4s-10)}P_0^{4S}$ bounds the raw loss by $4v/(1-v)<2^{-794}$ through 40. [The check](common_lanes.log) visits all 441 possibilities. On success the eight whole B0 products are uniform on the affine fiber holding the preserved observations, by translation. The success indicator depends just on the native products and earlier fixed data. Pay failure on a clipped test and remove the restriction on the substituted nonnegative integral. For block 29 this replacement is used **inside the nonnegative square** below.

## Blocks 14 and 15

Use [the earlier bound](../openings/opening.md) $2^{-96}$ in block 14, valid through local deficit 55. In block 15 all eight B0 products are substituted. No evaluation or guessed value remains. Use the 192 bundles in the twelve complete rows excluding 98. The [quota without a retained evaluation](../overlap/opening.md#erasures-on-the-opening-bundles) is now 558, since
$$
 192\cdot558>2(11774+1024\cdot40+764).
$$
The earlier three-step observation order and the point restriction remain valid. For the [restricted point mean](../overlap/opening.md#a-point-loss-shared-by-all-the-frequencies) the erasure factor is $2^{94}$. The common point loss plus three times the retained mean plus $480q^{-16}$ is below $2^{-100}$. This uses the entire extended law and the loss terms already inside this absolute character comparison. The separate B0 substitution cost is additional.

## Block 29

Keep the [factorization and layout](../box/comparison.md) on one proposal. At fixed setup U and nine common coordinates $\rho$ the image character factors as $A(m)D(y)C(m,y)$, with m the L1 masks and y the three other coordinates over the field of size $Q=q^4$. Only C depends on both. Retain the original outer test $y_i\notin\{0,1\}$, the point test with $9100,59,29$ from [the earlier interval proof](../coverage/last.md#smaller-exclusions-through-nineteen-missing-ranks) and the single-mask order cap 100. The interval proof at any **fixed erasure pattern** is independent of the total deficit. Each table with L erased positions and nonzero frequency contributes at most $2^{-\max(0,9.1-.059L)}$. The interval check covers all integers $0\le L\le154$ at positive exponent. The point loss is below $2^{-29}$ by the same table union. The three tests together cost less than $6/Q+2^{-29}+2^{-41}<2^{-28}$ per target. As before, recompute erasures on the comparison side. They depend on the observations before the fresh mask and point. The retained raw image agrees with the actual one on passage.

Apply Cauchy–Schwarz before expanding the outer point and its independent copy z. Use the normalized outer law after removing the excluded values, dropping its mass factor. The square of the absolute restricted expectation is at most the outer pair average of
$$
 \mathbb E_{U,\rho}\big|\mathbb E_m C(m,y)\overline{C(m,z)}\big|.
$$
Carry all remaining indicators in C. The point-only factors disappear by the triangle inequality. For selected pairs bound this by $\sqrt{B(y,z)}$, with B the expectation of the squared inner magnitude. [PairClasses.comparison and square](../pool/modules/PairClasses.lean) give this order. Apply the B0 replacement on B, since the consistency factor and the erasure test only require the preserved products, earlier binary chains, target addresses and B0. Drop the B0 success restriction on this nonnegative expectation. This avoids any comparison of the phase of the mask-only factor after substitution.

For fixed z let b be the maximum multiplicity among the eight ratios of outer interpolation weights $w_i(y)/w_i(z)$. Equalities between two ratios impose a multiplicative equation on the three independent odds $y_i/(1-y_i)$, uniform outside 0 and $-1$. Each exponent is $0,\pm1$ with at least one nonzero. A triple of equal ratios gives two equations with a two-by-two minor of determinant $\pm1$. The [script](common_lanes.py) verifies every triple. Hence
$$
 \Pr(b\ge2)\le28/(Q-2)<2^{-123},\qquad
 \Pr(b\ge3)\le56/(Q-2)^2<2^{-250}.
$$
Pay the latter directly in the squared bound. For $b=1,2$ the two outer points differ. Use the [same rank and distance proof](../coverage/last.md#spending-the-distance-and-rank-together) at each fixed pair for B. Each early frequency has at least $8-b$ early projected pairs. Indeed cancellation of a nonzero early coefficient in either column pair requires one fixed ratio. The four invertible pairs of outer indices for the rank proof still exist by flipping a differing bit.

With $c=3322+1024\Delta$, at most $18c$ adjacent factors are erased. Take $e_i=\min(1,59L_i/9100)$ for each table, $e=\sum e_i$, n nonzero tables and d their sum of $1-e_i$. The [weighted distance argument](../coverage/last.md) with 9100 layers at threshold t gives
$$
 n\le d+e,\quad d+(11/30)e\ge(8-b)t,\quad 9100e\le59\cdot18c .
$$
The all-eight distance exception is at most
$$
 8\cdot20\cdot3^{645}(3/(1-z_0))^{251}(1+2z_0)^{4816}
 /(2^{43\cdot129} z_0^t),\qquad z_0=.07.
$$
Keeping $132n/86$ bits for the earlier Hölder sum, the 7224 sets, multiplicity 84 and mean ordered rank 205 cost at most $2^{128\cdot94}(17/16)^{504}$. Take the following integer savings out of $9.1d-(132/86)n$. The B estimates include the $2^{-393}$ anchor exception and $q^{-20}$ from the ten late coefficients after the unconditional second moment.

| b | t | Distance exception below | Savings | Early sum below | B below |
|---|---:|---:|---:|---:|---:|
| 1 | 728 | $2^{-389}$ | 16284 | $2^{-4207}$ | $2^{-388}$ |
| 2 | 785 | $2^{-171}$ | 13364 | $2^{-1287}$ | $2^{-170}$ |

[SixteenLanes.extraction](../pool/modules/SixteenLanes.lean) proves both savings from the three inequalities. [The exact ledger](common_lanes.log) checks the probability costs. Thus the squared absolute expectation is below $2^{-194}+2^{-123}2^{-85}+2^{-250}<2^{-192}$. This gives the stated $2^{-96}$ comparison with the point, mask, outer and B0 costs charged separately.
