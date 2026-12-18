# How many changes can the available addresses absorb?

## The target dimension

Keep the [experiment and repairs](compression.md#experiment). Consider one output $a\in\{0,1,2,3\}$ at a time. Use the same [positions](../lateonly/argument.md#the-opening-rows-and-the-repair) as before,
$$
 P_a=64a+[27,47),\qquad J_a=[16,256)\setminus(64a+[14,53)).
$$
The twenty positions in $P_a$ carry the product bits. We can compensate on $J_a$ without ever seeing an unknown multiplier in this output. Put $A$ equal to the stack of $E,O$ and the 43 pure rows. In each big field measure
$$
 h_a=\operatorname{rank} A[:,J_a\cup P_a]-\operatorname{rank} A[:,J_a].
$$
Equivalently take linear combinations of the rows that vanish on $J_a$ and measure the dimension of their restrictions to $P_a$. This is a shortening of the row space. Enlarging the space can only increase that dimension. Write $h$ for a common upper bound in all eight tests.

A linear correction on $J_a$ realizes this loss. Split the image on the union into the image on $J_a$ and a complement, project the change due to $P_a$ onto the first summand and cancel it by a right inverse. Rows 65 and 109 add at most two directions per field. CRT combines the corrections into a big-ring linear map. See [residualRank](../earlyspan/EarlySpan.lean). We charge up to $h+2$ directions per field.

## Periods at most eight

If the root has column period $d$, each row of $E$ has period $n=6d$. For this argument it suffices that each row has this period on $[16,256)$. The pure rows have period $L=11p$. The opening rows have period $11p/\gcd(8,11p)$ since each slot contains eight successive layers from an eleven-digit decomposition of periodic within-row evaluations. In particular they have period $L$ too.

Enlarge the row space to the sum of all vectors of periods $n$ and $L$. On any set of positions its rank is that of the bipartite incidence matrix with edge $(j\bmod n,j\bmod L)$ at position $j$. Negate one side to orient the edges. The rank is the number of vertices less the number of connected components including isolated vertices. Compare $J_a\cup P_a$ with $J_a$. [Connectivity](geometry.py) and [separate field elimination](audit.py) give the following worst losses.

| $p$ | $d$ | $h$ at most |
|---|---|---:|
| 1, 2, 4 | 1 through 21 except 11, or 23 | 0 |
| 8 | 1 through 10, or 12 | 0 |
| 8 | 13 | 2 |

The same calculation for $p=16,d=5$ would give losses 0, 20, 20, 3. We exploit that all pure rows come from translates of one sequence.

## Sixteen rows

Here $L=176$. Work separately in each big field $K$. On $[16,256)$ enlarge $E$ to all $n$-periodic sequences and $O$ to all 22-periodic sequences. Keep just the eleven translates of the **actual** pure sequence. Write a combination in the form
$$
 f_j=e_{j\bmod n}+o_{j\bmod22}+\sum_{i=0}^{10}\alpha_i b_{(j+16i)\bmod176},
$$
where $b$ is row 66 extended periodically. This reindexes the physical shifts since $256/16$ is invertible modulo eleven. The next argument works for every such $b$ built from short slots, with no probability charge.

### Eliminating the constant direction

Let $H$ be the vector space of possible restrictions $f|_{P_a}$ for $f|_{J_a}=0$. Choose a linear lift of $H$ to coefficients $(e,o,\alpha)$ by lifting a basis. If $\alpha$ is constant, the late term has period 16. For every $1\le d\le10$ and $a<4$, the space of sums of periods $n,22,16$ has **zero** rank increase from $J_a$ to $J_a\cup P_a$. Both [the row calculation](quotient.py) and [the free-variable calculation](coordinates.py) check this first. Thus constant $\alpha$ implies the input to the lift was zero. The map from $H$ to the coefficients modulo constants is injective.

Suppose $\dim H>3$. Use a larger space of unknowns $(e,y)$ by writing $y_j=o_{j\bmod22}+\sum_i\alpha_i b_{j+16i}$ as an arbitrary 176-periodic vector. Initially impose only
$$
 e_{j\bmod n}+y_{j\bmod176}=0\qquad(j\in J_a).
$$
These equations hold for every lifted element. We will add only equations proved for **all** those elements under the dimension assumption.

### A test on eleven positions

Choose $0\le g<16$, a nonzero multiple $s$ of 22 below 176, and $v=0$ or $n$. Use the operator $D_s y(j)=y(j)-y(j+s)$ with indices modulo 176. For $v=0$ take $D_s y$, otherwise take $D_sD_v y$. Read the eleven positions $g+16k$, and take the resulting vector modulo constants. This gives a linear test on the current larger space. The first difference kills the opening term.

On the true lift the same test is cyclic convolution of $\alpha$ with the corresponding differences of $b$, modulo constants. Each of these base sequences has integer coefficient magnitudes at most 14. By [the short-coefficient proof](compression.md#cyclic-differences-of-short-slots), either the test is identically zero or its kernel consists only of constant $\alpha$. The latter would make the test injective on $H$ by the preceding paragraph. Therefore **any test with rank at most three on the larger space must vanish on the entire lift**. See [liftedProbe and probeRank](Eleven.lean). Append its ten equality constraints. This step uses the rank of the whole test. It does not assume independence of its entries.

[The trace](quotient.log) records one line for each $(d,a)$. Entries are $(g,s,v,\text{rank})$ and a dash means no tests are needed. The generator reduces differences from the first position by the current equations. It stops once the rank added by the twenty target observations is at most three. The [second implementation](coordinates.py) starts from a basis of free variables, enforces the old equations by substitution, takes **adjacent** differences around the orbit and recomputes the dimension lost before accepting each step. It also checks the final target dimension from scratch. The two implementations agree on 313 steps across all forty cases. All entries are defined over $F$, so these linear checks retain their ranks over each $K$.

The lifted restrictions on $P_a$ were all of $H$. They now lie in an image of dimension at most three, contradicting the assumption. We conclude $h\le3$ for $d=1,\ldots,10$. This resolves the two initial losses of twenty without charging the number of ways to choose a lift, a sequence or a successful proposal.

### A direct check for odd periods through five

There is a shorter certificate for $d=1,3,5$. For $a=0,3$ the incidence bound is already sufficient. For $a=1,2$, when $j,j+176\in J_a$, the two values of $e$ coincide. On residues modulo $n$ these equalities have exactly two components, the parity classes. Thus $e$ can be absorbed into $o$. The full $f$ now has period 176. The unobserved residues number 37 or 39. A 22-periodic term alone has no freedom because $J_a$ covers all residues modulo 22.

Take differences of $f$ separated by a multiple of 22 on one orbit. If at most three differences might be nonzero and the base difference sequence is nonconstant, then $\dim H\le3$. Indeed if the sum of the base sequence is nonzero the convolution is invertible. If it is zero, the three positions sum to zero and the kernel costs at most one dimension. [cyclicSum, constantKernel and threeHoles](Eleven.lean) prove this last dimension count using two positions and one pinned coefficient. Otherwise the difference is constant, hence zero wherever any of the eleven positions is known to have zero difference. Propagate equality across the whole orbit. Assuming $\dim H>3$, the [two fourteen-step sequences](geometry.log) force all remaining entries to zero. [The separate audit](audit.log) checks the linear restrictions for all six cases.

## The signed improvement

Take $d=5$ and true row period sixteen. Assume the representatives of distinct row types up to sign are independent in both fields. At least one exact type has an indicator on the sixteen indices that changes upon shifting by eight. A formal symbol represents each pair of exact type and image slot. Equal types use the same symbol and opposite types can use distinct symbols.

On each $J_a$, the sum of the spaces of periods 30 and 22 has dimension 50, also its upper bound on the union. Assign one slot $u$ of the selected type the symbol value one, all other symbols zero. For every indicator and every $a$, some $u$ increases rank by at least nine modulo the periodic space. [The enumeration](selectors.cpp) tests the 65,280 words that change upon a shift by eight. It removes the periodic columns by a spanning forest and takes the maximum over eleven choices. [The independent check](audit.py) recomputes one example in each resulting rank bucket directly with all 63 columns. Adding the pure rows increases rank on the union by at most eleven. Hence the formal test gives $h\le2$ whenever the chosen minor stays nonzero.

For each field and target this is a nonzero polynomial of degree at most eleven in the formal symbols. The representatives give independent raw images by the two rank hypotheses. For a type and its negative, [the disjoint-pair estimate](../localspan/signed.md#enough-disjoint-pairs) accounts for their shared raw words and carries. Across eight minors the cost is at most
$$
 88\left((q-819986333)/q\right)^{256}<2^{-71}.
$$
We choose the type, slot and minor before sampling. No union over words or assignments is needed for an individual root. Periods dividing eight use the previous incidence calculation directly.

## Local equalities instead of a global period

For any listed $(p,d)$ it suffices to make the six-digit early responses $n$-periodic **in each strip** $[16,256)$, without requiring periodicity between strips. In strip $r$ take the root columns
$$
 \lfloor(256r+16)/6\rfloor,\ldots,\lfloor(256r+255)/6\rfloor .
$$
Within this interval require equality of full root columns at distance $d$. There are 60 disjoint intervals. Other columns have no equality requirement. Each compared slot has the same digit number since the stride is $6d$. Thus these input identities hold on every passing response. The tests above use only those positions. The [count](coordinates.log) gives $120+60d$ column classes. This includes 1,500 for $p\le4,d=23$, 900 for $p=8,d=13$ and 720 for $p=16,d=10$.

There is also a choice of equalities built directly from the twenty targets. For $p\le8$ and each $j\in P_a$, put $\sigma=1$ for $a<2$ and $-1$ otherwise.

* For $p\le4$, pair $j$ with $j+132\sigma$ and apply opposite changes. The shift preserves $L$-periodic rows.
* For $p=8$, pair $j$ with $j+42\sigma$ and $j+88\sigma$ with $j+130\sigma$. Use coefficients $+1,-1,-1,+1$ in this order. The cross-pairs preserve the 88-periodic rows.

For either choice also pair $b$ with $b+24k$ for $1\le k\le10$, using $b=0$ for $p\le4$ and $b=3$ for $p=8$. These eleven positions form one whole orbit modulo $11p$. For every stated pair $(j,j')$ and each $0\le r<60$ identify root columns $\lfloor(256r+j)/6\rfloor$ and $\lfloor(256r+j')/6\rfloor$. Each paired slot uses the same digit. Hence all $E$ rows respect those pairs, and the changes on $J_a$ cancel every target variation on $A$. This gives $h=0$. [The first enumeration](geometry.py) gives 1,360 and 900 classes respectively. [The second](audit.py) checks 19,200 corrections, including all sixty row offsets and the other periodic terms.

For both constructions keep [the experiment conditions](compression.md#experiment) and count marks from the actual root. Scalar repair requires the tail columns to span as full polynomial columns over $F$. The class count alone guarantees neither span nor marks. For example one can assign nonzero constant polynomials with coefficients $\pm1$ per row residue and per class. Choose $p$ independent sign vectors on different tail classes, for instance the all-ones vector and its variations negating one of the first $p-1$ entries. This gives scalar repair and every mark. These digits are admitted since even the sum of all five positive powers $128^0$ through $128^4$ is below $q/2$. One can also make all rows multiples by signs of a single nonzero row. The latter requires only one nonzero tail class to span.

## Paying for the residual rank

Keep the [two chosen B1 reductions](compression.md#result-of-the-switch). On the good fiber before B1, the [twenty binary slots](../unseen/argument.md#the-available-data) determine both reductions. Thus any prescribed pattern has conditional mass at most $q^{-512}$. Do not expose their values yet.

For the comparison on output $a$, vary $P_a$, repair on $J_a$, then make the two outer repairs. Within this output the first repair touches only offsets 0–13 or 53–63. Their contributions to a dual pullback are known translations at the current fiber. The two outer repairs miss all outputs. The rank cost from $T_1$ is at most $1024(2+h)$ per field by the big-ring correction. The remaining scalar charge is
$$
 P_* = e+255+2047+5\cdot511=e+4857.
$$
D0 and B0 were both restored. The other constraints are A0 if needed, the first binary L0 product, the high part of A1, the four ordinary B1 products and D1. Later binary products read earlier addresses. All multiplier maps in this count are known before measuring B1. See [the residual observation argument](../partialrank/products.md#four-final-outputs).

A failed projection would put the bit string in a short list determined by this data. For the full width, two active small factors permit inversion on the whole ring and one bit per pivot. One active factor permits [rotation separation](../unseen/argument.md#a-dimension-fact-used-twice) on the residual $T_1$ span with four choices per projected pair. Taking the union over the four outputs and the possible duals costs at most
$$
 4\left(q^{128}2^{P_*+2048(2+h)}+2q^{64}4^{P_*+1024(2+h)}\right)/q^{512}.
$$
For a set of $w$ coordinates confined to a half, every nonzero dual uses both factors by [halfDual](../partialrank/PartialRank.lean). For $N$ tests the same bound becomes $N2^{P_*+2048(2+h)}/q^{512-w}$. Use the [two halves](../lateonly/argument.md#projected-outputs) or [96 windows per output](../freerows/windows.md#preserving-the-energy-exactly). These windows preserve the energy in their weighted average. The [exact costs](account.log) are all below $2^{-520}$ under these limits.

| Width $w$ | Tests $N$ | Maximum $h$ with scalar repair | Maximum $h$ with CRT repair alone |
|---:|---:|---:|---:|
| 128 | 4 | 0 | — |
| 64 | 8 | 2 | 1 |
| 23 | 384 | 3 | 2 |

Now expose the remaining products on each relevant fiber. On success the projection is uniform by full rank there. The calculation uses each projection separately. For $p=16$ and arbitrary dependencies the present $h\le3$ result uses **scalar repair**.

## Probability and prices

For the response moments, drop unrelated later conditions on nonnegative integrands and expose only $T_0$ and the independent response coins. The first 256 tape entries are still uniform by tail repair. For [mixed terms](../characters/rows.md#which-rows-are-needed) choose the row sets distinct modulo eleven. They are independent by the ten directions on a full period.

For [the middle terms](../pairedlaw/kernel.md#what-is-averaged-first), the ten selected late rows have distinct residues modulo eleven. They must be independent modulo the fourteen early rows. For strip-periodic inputs any common vector on the strip has periods $n$ and $L$. On a consecutive interval of length at least $n+L-\gcd(n,L)$ such a vector has period $\gcd(n,L)$ by the Fine–Wilf lemma. Equivalently, on residues modulo $n$ the equalities for shifts by $L$ include all edges except at most one per cycle, so each cycle is connected. [The strip checks](coordinates.py) verify this length is at most 240 and the gcd divides $p$. Thus the common vector is constant on every late orbit. For the target-based equalities it is constant on at least the one specified orbit. In either case the ten late rows remain independent modulo the early span by [the orbit argument](compression.md#one-uniform-image-per-orbit). This yields uniformity given all fourteen early values. An active early row individually gives a uniform product by shortness. The early rows can still depend on one another.

Use the [whole-block split](../pairedlaw/kernel.md#keeping-whole-blocks-together) with the same shared masks for the high terms. The same orbit argument applies to the relevant high positions. Retain the [opening moments](../shortspan/openings.md) and [eleven usable blocks](../partialrank/rows.md#inputs-and-events) by activity. A marked row vanishes on a passing draw with mass at most $2^{-128}$ by [one fixed mask](../pairedlaw/witness.md#one-active-column-suffices). Charge at most 57 marks. All input tests, rank choices and comparisons are analytic and leave the sampling procedure unchanged.

[The ledger](account.py) adds the orbit and compression costs, the largest applicable list cost, the optional signed-minor cost and the mark allowance. After the [first-passing factor](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) of at most 1.009 on these new costs and the already transferred $2^{-119}$ allowance from the [matching comparison](../localspan/proof.md#probability-ledger), the total is below $2^{-70}$. The existing $2^{-30}$ reserve suffices. Apply the same [exhaustion argument](../shiftprice/joint.md#charging-an-exhausted-search) using the [full-output table](../localspan/ceilings.log) or [half and window tables](../pairedlaw/profiles.log). These give the [stated joint bounds](README.md#claim-and-scope) with no change to the prover, verifier, caps, tape or proof format.
