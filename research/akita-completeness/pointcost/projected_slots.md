# Four-coordinate opening projections from one active slot

This note tightens the true pooled response test in all_openings.md. It uses the same fixed-input ideal experiment and 73,231-byte schedule. All project paths refer to the research directory at bb6b6699e62c8eff258f879c5868e3b03209b3de. Computed numbers are ceilings for written probability arguments.

## Scope of the stronger comparison

In response blocks 0 through 11 test any L1 low plane contained in the block. It contains sixteen logical cells. It suffices that the underlying column $j$ has **one** S1 slot from an active T0 image. This means $256r+j=16768+11i+s$ for $0\le s<11$ and $M_{i,:}\ne0$. In each block where the test applies, the earlier four-coordinate opening moments of shortspan/openings.md hold outside the stated exceptional event. The other entries of the root and repeated setup observations are unrestricted.

| Sufficient condition per tested block | Selected union over up to 12 blocks | Sufficient total active root rows to cover all 12 |
|---|---:|---:|
| One active slot | $232\cdot10^{-9}$ | 901 |
| One active slot with no top plane | $1.72\cdot10^{-15}$ | 913 |
| Two slots from one active image in one S1 row | $1.97\cdot10^{-19}$ | 909 |
| Either of the last two tests | $1.72\cdot10^{-15}$ | 905 |

The union bounds cost only one early selection factor. For a mixture of tests, sum the per-block costs from the applicable rows, namely one twelfth of the corresponding union. A top-free slot satisfies $(8s\bmod11)\le2$. The eligible counts follow by direct enumeration. In particular the counts are sufficient, and many much smaller active sets also qualify.

Blocks 16 through 28 retain the live-half or all-zero dichotomy of shifts/argument.md. In block 15 or 29, any live half from rows below 109 suffices by the same argument. In block 15 this includes rows 0 through 3 and a half of row 4. Block 29 contains the second half of row 108. If none of the available halves is live one must still account for any other entries of that block. The opening estimate below gives a pointwise option there. The scalar bound of all_openings.md applies without testing these cases.

For the **original** $D$ multiply a charged exceptional probability by at most $5\gamma S/g$. For $D_0$ charge the probability directly. The rank comparison preserves the conditional point moments, after which the actual masks and image prices still enter the response calculation. For a genuine pointwise alternative on any reached prefix see the last two sections.

## Compress the four field directions without losing information

For a fixed S2 block let $s_h$ be its packed length-128 vertices. Set $Y=X^{16}$, $e_0=1$, $e_j=Y^j+Y^{-j}$ for $1\le j\le3$. Use $K=\mathbb F_{q^4}$ and the same multiplication as in excess/argument.md. The opening matrix has rows the coordinates of $e_j(s_h-s_0)$ for $j=0,1,2,3$ and all vertices. Suppose a set of $d\le4$ columns has deficient rank. Its integer entries have magnitude at most 64. All $d$-minors are bounded by $4!64^4<q$ and vanish over $F=\mathbb F_q$. They vanish over the integers, giving a nonzero rational dependence among the chosen physical coordinates.

To handle this dependence before reduction, work in
$$
 O=\mathbb Z[t]/(t^4-4t^2+2),\qquad
 (e_0,e_1,e_2,e_3)=(1,t,t^2-2,t^3-3t).
$$
The defining polynomial is Eisenstein at two. Embedding $t=Y+Y^{-1}$ with $Y^8=-1$ gives the same integral multiplication. The identity
$$
 t^4=2(2t^2-1),\qquad (2t^2-1)(7-2t^2)=1
$$
and $O/(t)=\mathbb F_2$ show that $t$ is prime and $t^4$ is associated to two.

In the packing of law/prefix.hpp each logical vector $x$ represents exactly
$$
 \sum_{k=0}^{15}X^k(A_k+Y^4B_k),\quad
 A_k=\sum_{j=0}^3x_{4k+j}e_j,\qquad
 B_k=\sum_{j=0}^3x_{64+4k+j}e_j.
$$
Indeed $Y^{-j}=-Y^{8-j}$, which recovers both paired signs. Let $\tau$ read the constant coefficient in the $e$ basis. The form $\tau(e_i e_j)$ is diagonal with entries $1,2,2,2$. Twice every rational combination of physical coordinates can therefore be written as
$$
 \tau\left(\sum_{k=0}^{15}(a_k A_k+b_k B_k)\right)
$$
with coefficients in $O\otimes\mathbb Q$ depending rationally and linearly on that combination. The four multiples by $e_j$ and nondegeneracy of the form imply that the value **inside** $\tau$ is constant among the vertices. Nonzero combinations give nonzero coefficient tuples because the packing is invertible over the rationals.

### How many normalized equations are possible

Clear integer denominators and divide by the largest power of $t$ common to the 32 coefficients. This terminates since powers of $t^4$ are associated to powers of two. At least one coefficient is now a unit modulo $t$. The normalized tuple belongs to one of the four rational subspaces $t^{-r}V$, $0\le r<4$, up to a common unit. Here $V$ is the original rational image of the $d$ selected physical columns. In detail, if the power removed is $4m+r$, divide instead by $2^m t^r$. This retains integrality and a unit coefficient modulo $t$, and uses only a rational rescaling in addition to $t^{-r}$.

Intersect each subspace with the ambient integer lattice in the $e$ basis. The intersection is saturated, of rank at most $d$. Its reduction modulo $2^b$ therefore has at most $2^{bd}-2^{(b-1)d}$ vectors with at least one odd entry. For example, extend a basis of this primitive lattice to an integral basis of the ambient lattice. A normalized equation has an odd coordinate because of its unit coefficient modulo $t$. Multiplication by odd scalars modulo $2^b$ is free on such vectors and preserves the constant-value condition. The number of tests per chosen set of $d$ columns is thus bounded by
$$
 L(b,d)=4(2^{bd}-2^{(b-1)d})/2^{b-1}.
$$
Use $b=2$ for any slot or $b=3$ for a slot with no top plane.

## One unknown mask

Fix a qualifying T0 image, $h=1$ or $2$ of its slots in the same S1 row, and a normalized equation modulo $2^b$. In the one-proposal experiment hold the tape, L0 proposal and all L1 masks but this row's mask $m$ fixed. At each of the $h$ selected L1 columns, the full low plane belongs to the target block. The 16 cells of each such plane must all give the same constant in $O/2^b$. On a passing proposal each low digit is its integer response coefficient modulo $2^b$. Extend that necessary condition across stops by using the integer sum, as in shortspan/openings.md.

Write $p$ for the conditional probability of the necessary condition. Expand $p^2$ by two indices $m,m'$ of the mask average. The part with equal supports is bounded by $2^{-98}p$, since fixing the first mask leaves one possible support of the second. For distinct supports write $D=m-m'$. The unknown offsets, even if they depend on the full setup, cancel. The projected responses from $D$ and the chosen slots alone must be constant across all $16h$ readings. This uses one common constant with at most $2^{4b}$ possibilities.

### Rank of the 64 scalar tests on a slot

The 32 coefficients act on groups of four logical entries. A group numbered $k$ uses four consecutive stride-16 lanes starting at residue $4(k\bmod4)$. Within each lane they use the positions $8j+\lfloor k/4\rfloor$ for $A_k$ and $8j+\lfloor k/4\rfloor+4$ for $B_k$, $0\le j<16$. Select the four lanes containing a coefficient that is a unit modulo $t$, and consider the map on those input lanes alone. The eight taps $c_0,\ldots,c_7$ on them are elements of $O$, at least one a unit modulo $t$. The output is 16 elements of $O$, hence 64 integer scalar rows. The other lanes need no rank claim.

Write $Z$ for the stride variable of the 128-entry negacyclic lanes. In $O/2=\mathbb F_2[t]/t^4$ use the basis $1,t,t^2,t^3$. Multiplication by each $c_i$ is triangular, with the same residue $c_i\bmod t$ on its four diagonal entries. Thus modulo two the 64-row matrix has four diagonal blocks, each testing shifts by eight of the product of the support difference with a nonzero binary filter of span at most seven. Taking transposes may reflect the mask, which preserves its order. Put $\nu=\operatorname{ord}_{Z+1}(D\bmod2)$, so $1\le\nu\le127$ on distinct supports of the same weight. Each diagonal block has rank at least
$$
 r=\left\lfloor(128-\nu)/8\right\rfloor.
$$
Indeed the product has order at most $\nu+7$ unless it is zero, in which case $r=0$. Shifts by eight span the same space as multiplication by $(1+Z)^{8j}$ for $0\le j<16$. The surviving products have distinct orders below 128. This gives the required $r$ shifts. Choosing the corresponding minors along the triangular diagonal gives binary rank at least $4r$.

There is a stronger integral assertion. Before applying $D$, **any** scalar row combination with an odd coefficient gives a nonzero binary vector on at least one lane. In fact the sixteen groups of eight taps are disjoint, and at a unit tap multiplication by $c_i$ is invertible modulo two. On a lane with a nonzero binary vector its polynomial has $(1+Z)$-order at most 127 in $\mathbb Z[Z]/(Z^{128}+1)$. The same holds for $D$ on distinct supports. As in foldlaw/argument.md, $1+Z$ is prime and its 128th power is associated to two. The product therefore has order at most 254 and cannot be zero modulo four. This argument uses scalar lanes after expanding the integral basis of $O$.

It follows that a left kernel vector modulo $2^b$ has all coefficients divisible by $2^{b-1}$. Otherwise remove the common smaller power of two and contradict the modulo-four assertion. The remaining binary kernel has dimension at most $64-4r$. Hence a uniform logical input maps to an output of maximum atom
$$
 2^{-64(b-1)-4r}.
$$
For the cardinality identity, the left kernel is the annihilator of the output image under the standard additive character pairing on $(\mathbb Z/2^b)^{64}$. Its cardinality times the image size is $2^{64b}$.

### Integrating on one image grid

Any active T0 image is marginally uniform by the short-unit argument. Remove every unrelated restriction before comparing the nonnegative distinct-support test. Enlarge the 2,048 source words to the full centered 32-bit grid at density $\rho_0=(2^{32}/q)^{2048}$. The first ten balanced radix-eight digits are independent uniform. Conditional on them the last digit is uniform among four consecutive values, so its residue modulo four is uniform and independent of the other ten. Thus all chosen slots of this one image are independent on their respective residue grid, even at $b=2$ when their planes share native words. This is a comparison of the single retained image after the offsets have cancelled.

For the distribution of $\nu$ let $A(128,v,j)$ be the binary weight enumerator in [the binary recurrence](../lowcost/low_charge.md). For distinct supports the mass with $\nu\ge v$ is at most
$$
 d_v=\min\left(1,2^{-196}\sum_{j=1}^{31} A(128,v,2j)
                 \binom{2j}j\binom{128-2j}{31-j}\right).
$$
This counts all support differences of the indicated weight, also allowing supports outside the colex segment in the numerator. It excludes the zero difference. For $v=1,9,\ldots,121$ define
$$
 z_v=2^{4b-h(64(b-1)+4\lfloor(128-v)/8\rfloor)} .
$$
Take $z_{-7}=0$. The preceding bound, summation by parts on the steps of $r$, and Jensen for $p^2$ give
$$
 (\mathbb E p)^2\le2^{-98}\mathbb E p+
 \rho_0\sum_v d_v(z_v-z_{v-8}),\qquad
 \mathbb E p\le2^{-98}+\sqrt{\rho_0\sum_v d_v(z_v-z_{v-8})}.
$$
The $p$ here is for the extended necessary condition on the original raw law. Restricting to prospective L0 passes before integrating its setup-independent coins does not increase this bound. The two indices in the square do not constitute two protocol executions.

Sum this over $\sum_{d=1}^4\binom{128}d L(b,d)$ tests and the covered blocks. Transfer back once by $T=251/250$. This gives the first table. The earlier four-coordinate moment comparison now applies directly because the tested matrix is already physical and includes all four field directions.

## A legal case outside the projection

A dichotomy claiming that every block has the old projection or deterministically low energy is false. Take the only nonzero root digit entry to be
$$
 M_{512,0}=1+X+\cdots+X^{31}.
$$
This is a legal low radix-128 digit. Use support rank zero and positive signs for the relevant L0 and L1 masks, which are allowed by refs/stream.rs. In L0 this gives 31 ones and ten twos on the first 41 positions of stride 32. The polynomial above repeats each entry in a consecutive run of 32. These values fit the first of the six corrected radix-eight response digits. The only active response slot in S1 is row zero, column zero.

The T0 slots lie in S1 columns 128 through 138, the root partial opening in columns 192 and 193, and the nonlinear suffix in 128 through 194. Thus in the L1 columns feeding block zero only column zero can contribute. No L0 or L1 coefficient bound is close to failure. Every column has at most three occupied slots and $3\cdot31\cdot4<1912$. The L1 response at column zero repeats entries in runs of sixteen because the mask uses stride sixteen. In every S2 cell in block zero, the physical entries at $4j,4j+1,4j+2,4j+3$ are identical. The same equality holds after multiplying by each $e_i$ because all shifts are multiples of sixteen. The projection fails already at two columns.

Despite these equalities all 128 coordinates have a nonzero column in the projection matrix. In the common E2 point, fix all bits to vertex 19 except the bit of weight 64. Give vertex 19 the extension weight $-2e_2$ and vertex 83 the complementary weight. This is possible by setting that bit to $1+2e_2$. Vertex 83 is zero. The resulting scalar entries, in groups of four, are 24 copies of $-8$, four zeros and four copies of $8$. Thus the low digit energy is $28\cdot7\cdot64=12544$. The point has positive mass under the actual extension law. This shows a limitation of deterministic caps and projection claims. It makes no assertion that this energy is frequent.

The all-positive instance has projection rank 24. Flipping just sign 17 of the L0 mask preserves the displayed point calculation and gives rank 32, exactly the number of groups of four. Both cases are checked in empty_slot.py. These are illustrations of the projection test only, with no change in the admitted input class or the sampler.

## Pointwise prices for repeated or otherwise dependent inputs

At any actual prefix use the same 128-column projection matrix. If a column vanishes, its scalar output is fixed at its Boolean value. Pay the exact digit energy. Merge two columns only when their four-direction functionals coincide at all vertices, including the base value. The corresponding scalar outputs are then identical for every opening point, so add their weights. For the remaining representative columns, partition into groups such that each set of at most four within any one group has full rank. Singletons always work. Dependence between groups is arbitrary.

For group $A$ of nonconstant representatives with merged weights $a_i$, let $D_A$ be its energy minus $\tfrac{43}{2}\sum_{i\in A}a_i$. Define
$$
 n_A=\frac{q}{q-128\cdot99}\frac{1513}4\sum_{i\in A}a_i^2+.001,\qquad
 n=\left(\sum_A\sqrt{n_A}\right)^2 .
$$
With $D=\sum_A D_A$, the following estimates hold conditional on the prefix, integrating just the fresh point.
$$
 |\mathbb E D|\le.001,\qquad
 \mathbb E D^2\le n,\qquad
 |\mathbb E D^3|\le\sqrt3\, n^{3/2},\qquad
 \mathbb E D^4\le3n^2 .
$$
For the mean sum the one-digit field error $224\cdot42.5\cdot99/q$ and the bias error $(9/q^4)224\cdot1200$. For degrees two and four expand within each group and use its four-coordinate projections as in shortspan/openings.md. The total character error at degree $s$ is at most $(9/q^4)(224\cdot1200)^s$. After reassembly bound the nonnegative even moment under independent field coordinates by the independent digit grid with density $q/(q-128\cdot99)$. The grid variance per digit square is $1513/4$, and its centered fourth moment is less than three times the square of the variance. The extra .001 in each $n_A$ covers the character errors. Minkowski gives the two even moment bounds for the sum of the groups. Cauchy gives the absolute third-moment bound. The mean bound was for the whole sum from the start.

For an ordinary fully projected cell the rounded value is 157353. For the sign-flipped example one group of 32 representatives of weight seven gives $\lceil n\rceil=593098$. Thus the explicit repeated-column instance still admits a useful conditional charge. If a third-moment sign is required in another calculation, this bound supplies only its absolute value.

### A finite cap on the actual pooled excess

For each prospective L2 mask set use [the pre-opening upper bounds](all_openings.md#direct-use-in-the-original-pooled-response) $b_j$. This includes 224 in columns 80 through 271, even when the column has no opening. Before averaging over the point replace $C(E_j)$ by the larger $C(b_j+U_j)$, with $U_j=0$ outside columns 0 through 239. Let $c_j$ be the exact fixed energy plus the just-defined nonconstant center. For a pre-point threshold $z_j$ and any $a_1\in\mathbb R$, $a_2,a_4\ge0$ define
$$
 Q_j=\max_{0\le l\le14336,\ l\in\mathbb Z}
 \left((C(b_j+l)-z_j)_+-\sum_{r=1,2,4}a_r(l-c_j)^r\right)
 +.001|a_1|+n a_2+3n^2 a_4 .
$$
On a wholly fixed opening simply use the positive part of $C(b_j+U_j)-z_j$. The moment bounds prove $\mathbb E_{\rm point}(C(E_j)-z_j)_+\le Q_j$. It is valid to minimize using any available coefficients or the tighter scalar convex bound in all_openings.md on its good branch. Purely deterministic support reductions may also restrict the maximization interval.

For the original $P$, take $\sum_j z_j=\alpha V$. In columns with no opening use $(C(b_j)-z_j)_+$ at the chosen thresholds. For any such allocation,
$$
 \mathbb E_{\rm point} P\le\min(S-\alpha V,\ \sum_j Q_j)
$$
on the enabled branch, using zero on a failed coefficient proposal or on the disabled branch. This can be averaged over the original L2 masks and inserted directly in $D$. For $D_0$ use instead total threshold $(\alpha+\beta_0)V$ and cap $(S-(\alpha+\beta_0)V)_+$. These hold pointwise at the prospective mask set because the thresholds and bounds can be chosen before observing the shared opening point. These comparisons leave expectations over the joint mask and setup law. They do not establish a small universal constant for the remaining response cost.

## Reproduction

Run python3 with bytecode disabled, passing the archive research directory as sole argument to projected_slots.py and projected_controls.py. The former imports all_openings.py and the latter also uses empty_slot.py. Run empty_slot.py without an argument for the two repeated-input cases. The checks use only the standard library. The corresponding .log files record the outputs.

The controls verify the exact integral packing and trace pairing, the unit in the relation for $t^4$, binary shift ranks at every valuation, the lifted left-kernel count through moduli four and eight in two smaller lane dimensions, low-plane placement and the residue grid. They also recompute the collision bound by allocating mass in descending order over all 127 possible orders. The repeated-input check computes the compressed and full ranks over the scheduled prime field and evaluates the stated common point. These checks do not mechanize the general probability proof.
