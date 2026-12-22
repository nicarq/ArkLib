# Both physical low sides on the original law

For **every fixed admitted root and ordinary query** of the direct 73,231-byte schedule in `historymass/README.md`, the following upper bounds hold in energy units. Use the shared ideal scalar setup and fresh independent coins at distinct labels, the original retries and coefficient tests, and the original proof. Write $L(p)$ for the actual extended low energy on one raw L2 mask draw, $L_j=L(p)+L(p+512)$ with $p=171j\bmod512$. The sums on selected prefixes use the reached mass, without normalizing it.

$$
 \mathbb E[1_{R_2}\mathbb E_{m_2}\sum_{j<512}L_j]\le 9\,464\,872,
 \qquad
 \mathbb E[1_{R_2}\mathbb E_{m_2}L_j]\le22\,075 \quad (j<512).
$$

The latter bound is **20,698** for at least **472** columns. Each column has a side with selected mean at most **7,739**. The 20,698 estimate holds on **all 512 columns** when at most six of the first 256 root digit columns are occupied, with no restriction on later columns. See [the placement tests](last.md#when-the-stronger-opposite-side-estimate-covers-all-512-pairs). The ordinary deterministic bounds were 14,336 for a side, 28,672 for a pair and 14,680,064 in total. The arithmetic also gives 9,464,872 with one raw proposal per level through L2, zero across prior stops, with 22,074 and 20,697 for the corresponding pairs. All quantities use actual physical sides, which can share masks and be dependent. The zero root has zero low energy. No test is added to the prover.

These estimates remove part of the unrestricted low-energy uncertainty. They **do not bound the full charge by the 100,309 ppb diagnostic**. The middle, high, image and opening prices can depend on the same samples, and even a first moment of their sum does not control every hinge. Nor does a small sum of low expectations imply the required maximum tail in `fourword/residual/envelope.md`.

A [separate calculation](direct.md) uses the same active bit windows to lower the older [image occupancy bound](../columns.md) on the reached charge from 12.328955858 to 12.304657178. The [last T1 window](../lastrow/README.md) gives a stronger bound using more information about the energy distribution.

## Reading the proof

* [Local estimates](local.md) proves a low-side gain from the actual L2 mask, handles L1 carries, and treats inactive rows. It uses the exact packing and a rank-seven binary test.
* [The setup projections](setup.md) handles live T1 cells, T0-fed cells and partials, B0 reduction, late T1, early B1 and D1. In particular the nonlinear suffix of S1 is retained.
* [The binary windows](bits.md) gives a stronger bound on one side of **every** physical column via pairs of L1 sign assignments, including partial overlaps with the active bit plane.
* [Quotient and last windows](last.md) treats the remaining three A1 groups by varying signs and supports in an early live row. It records much weaker strict gains on the last 40 opposite sides.
* [Assembly](#assembly) combines these without adding gains at overlapping channels. [Reproduction](#reproduction) records the scripts, checked lemmas and limits of verification.

## Law and geometry

Use the experiment in `historymass/README.md`, `pooledcost/law.md` and `residualrank/response.md` in the [research tree](../../README.md). All source references are relative to that root. Let $q=2^{32}-99$, $F=\mathbb F_q$, $K=\mathbb F_{q^4}$ and $R_n=F[X]/(X^n+1)$. Setup is a single tape of independent uniform scalars, and every read of a given address returns the same scalar. I use the exact paged setup comparison of `fullrank/review.md` as in `historymass/README.md`. No statement about a fixed implementation seed follows.

Use the **corrected** six base-eight response slots at L0, as in `reference/model.py` and `reference/profiles.cpp`. Do not use the earlier special family's base-128 response line from `moving/history.hpp`. The root digit matrix $M$ still has 1024 rows and 2560 columns of degree below 2048 with coefficients bounded by 64. A nonzero row is called active. $T_0=MU$, using the first 2560 big tape slots of length 2048. The mask at L0 has 41 distinct shifts with stride 32 and independent signs. At L1 and L2 take the first $2^{98}$ size-31 supports of 128 shifts in colex order and independent signs. L1 has stride 16, L2 stride 1. Each row mask is used throughout its level as prescribed.

On a passing L0 draw, S1 has 110 rows of 256 big slots. Each entry is bounded by 4. The first 60 rows hold the six response slots beginning at $6j$ for root column $j$. E0 opening slots follow, then T0 row $i$ contributes eleven slots beginning at $16768+11i$. Row 109 columns 128 through 194 contain the remaining suffix, including the high quotients and bits. $T_1$ is the product of this matrix with the first 256 big slots of the **same** setup.

Let $x_{bp}$ be the logical 128-scalar S2 cell at $1024b+p$. For $0\le p<1024$, $0\le b<30$ put
$$
 z=\sum_b m_{2,b}*P x_{bp},\qquad
 L(p)=\sum_{i<128} w_i d(z_i)^2,\qquad
 d(v)=((v+8)\bmod16)-8,\quad w_i=2-1_{4\mid i}.
$$
Here $*$ is integer negacyclic convolution of length 128. $P$ is `pack` from `law/prefix.hpp`. It maps 32 logical positions divisible by four to singletons. At each of the other 48 pairs $(4k+j,64+4k+4-j)$ with $0\le k<16$, $1\le j\le3$, it takes $(a,b)$ to $(a+b,b-a)$ and permutes positions. Thus $\sum_iw_i=224$ and $L(p)\le14336$. The integer bounds $110\cdot31\cdot4$ and $30\cdot31\cdot16$ keep both responses inside $(-q/2,q/2)$. Extend the low and carried-middle residues across coefficient failures. Set an out-of-range L1 high digit to zero on the failing coordinate. Only comparisons against nonnegative functions use this extension. Each L2 output contributes to columns $3p+d'\bmod512$ for $d'=0,1,2$ by `moving/history.hpp::randomResponse`. Thus the two low sides are as stated.

For an S2 index $z'=1024b+p<12288$ read L1 response column $c=\lfloor z'/48\rfloor$, plane $\lfloor z'/16\rfloor\bmod3$ (low, carried middle, high), and times $8(p\bmod16)+u$, $0\le u<8$, in each of the 16 residue lanes. Position $16u+\ell$ reads lane $\ell$. Each plane occurs four times at every $p$. Next are 32 cells per E1 row on $[12288,15808)$, and 128 cells per T1 row on $[15808,29888)$. T1 row 109 occurs at $p\in[64,192)$ of block 29. The rest of block 29 is as follows.

| $p$ | Contents |
|---|---|
| $[192,224)$ | consistency quotient Q1 |
| $[224,352)$ | A1 high quotient |
| $[352,416)$ | four B1 high quotients, 16 cells each |
| $[416,432)$ | D1 high quotient |
| $[432,752),[768,832)$ | negative bits |
| $[752,768),[832,840)$ | first and second compression high quotients |
| $[840,1024)$ | zero padding |

See `moving/history.hpp::secondLevel`, `moving/points.hpp`, `law/prefix.hpp`, `row4/rank.md` and `support.py`. Unless expressly restricted, each marginal argument first fixes the pre-setup choices including a passing raw L0 draw. $G(p)=14336-\mathbb E_{m_2}L(p)$ denotes the gain at fixed S2, with $0\le G(p)\le14336$.

## Assembly

For a nonzero root choose any active row $i$ and any occupied root column $j$ in advance. All flags used to combine unconditional expectations below depend only on that root and pre-setup coins. A flag requiring the realized setup is used inside its own local proof, never to decide between two marginal estimates.

1. The ordinary gain is 1474 on $[0,64),[432,752),[768,832),[840,1024)$ and 1377 on $[192,224)$. The setup arguments add $[96,160),[352,384),[416,432)$ at 1474, subject to the sparse-lane exception for $[96,160)$. In total these cover 776 positions. For $[96,160)$ the sparse-lane loss is covered by the margin in the underlying 0.875 estimate. When a setup test for E1 on row 109 is used, its failure cost is also absorbed in that margin.
2. Slice $b=\lfloor i/128\rfloor$ gives 512 sides at gain at least 6598 and mean gain at least 6991 on **each complete 16-position group**. The union with the preceding 776 has size 936. Its complement comprises $[80,96),[240,256),[288,304),[336,352),[384,400),[832,840)$. The three A1 groups in this list have gain 1662 except for a pre-setup event of mass at most $a=1441\cdot1442/(2\cdot2^{29})+2^{-25}$. Even after charging that event their gain exceeds 1658. Thus there are at least 472 improved opposite sides. The 40 strict gains in [the last windows](last.md) are omitted from all main numbers.
3. Every one of the eleven slots of $T_0[i]$ marks a complete group $\lfloor p/16\rfloor=3(16768+11i+v)\bmod64$ at gain 9494. Each S1 row $r$ touched by them marks its E1 group pair $2r,2r+1\bmod64$ at gain 8231, and if $r<109$ it marks the eight groups beginning at $28+8r\bmod64$ at gain 9519 via T1.
4. At least one of rows $r<60$ is live except on raw mass $2^{-41}$. Indeed on a nonzero stride-32 lane of an occupied root column, changing the 41 signs in one active root row is injective by shortness in $R_{64}$. With all other masks fixed at most one assignment gives the zero response. This live row marks its eight T1 groups. If $r<27$ or $27\le r<55$, it also marks B1 group 22 or 23 at gain 9519.
5. If either of the two address sets $J_3,J_4$ from [the setup proof](setup.md) contains no occupied column, take 9333 on all T1[109] cells. Otherwise both rows 3 and 4 mark their eight T1 groups and B1 group 22 is live, outside the sparse-lane exceptions. Include both exceptions and the preceding zero-response event at total cost $e=2^{-41}+2\binom{64}3/2^{35}$.

`aggregate.py` enumerates every $i<1024$, $r<60$ and both cases in step 5. It takes the strongest listed gain per position, using complete 16-position groups for the averaged F0 gain. The only split is $[832,848)$, outside F0 in both edge placements. All putative cases give total gain at least $B=5\,215\,360$ before exceptions. This is a lower estimate over an enlarged set of placements, with **no claim that a minimizing tuple is attainable**. Only 48 positions can use the A1 estimate, hence the error $48\cdot1662 a$ even if the A1 and other exceptions overlap. This proves the raw bound $1024\cdot14336-(1-e)B+48\cdot1662a$. A stopped L0 sample contributes zero energy and therefore at least $B$ gain.

### Original first-success measure

Use `carry/argument.md`, first passing draws, and `residualrank/response.md`. The one-draw pass floors are $p_0=1-0.0032792826$ and $p_1=1-0.0000000015$. At any fixed prefix, summing earlier failures multiplies the mass of one passing value by at most the reciprocal of that prefix's true pass probability. At L0 the coefficient predicate and its pass probability are independent of the setup. Thus, after dropping extra stopping indicators against nonnegative energy, we can integrate the raw L0 law restricted to coefficient passes **divided by its own pass probability**, with the untouched uniform setup. Its total is one and pre-setup failures of mass $a,e$ cost at most $a/p_0,e/p_0$. This is a domination of selected values, not a conditional distribution on a reached transcript. At L1 take the uniform factor $1/p_1$ on the nonnegative extended energy. There is no selection factor for the prospective raw L2 mask. In particular the selected upper bound is
$$
 \frac{1024\cdot14336-B+(eB+48\cdot1662a)/p_0}{p_1}\le9\,464\,872 .
$$
The finite numerical implication is `PooledCost.LowCover.selected`. The more conservative factor $1.003291$ directly on the entire raw upper bound gives 9,496,020. For the pair figures, use gains 6598 and, where applicable, at least 1377 on the opposite side after L0 comparison, then divide by $p_1$. One may also drop a subset of sides or restrict to any enabled raw proposals when bounding the same nonnegative sum.

### Relation to the original charge

Write $Y$ for the capped pooled price on the enabled pass, zero otherwise, exactly as in `pooledcost/law.md`. Keep $V,S,\alpha,\beta_0,\gamma,g$ and $x_D$ from `residualrank/response.md`. For example, a valid line on each prefix
$$
 \mathbb E Y\le cV+I+h+\lambda\mathbb E_{m_2}\sum_j L_j,
 \quad c\ge2,\quad I,h,\lambda\ge0,
 \quad\mathbb E[1_{R_2}h]\le b
$$
with fixed $I,c,\lambda$ implies
$$
 \mathbb E[1_{R_2}D]\le
 \frac{5\gamma}g\left[S-
 \frac{\alpha+\beta_0}{c}(S-I-b-9\,464\,872\lambda)\right].
$$
The checked implication `PooledCost.LowCover.charge` applies `PooledCost.PooledColumns.integrate` with $r=1/2$, $k=(S-I)/c$ and error $(h+\lambda\mathbb E\sum L_j)/c$. The Lean identifier `beta` there denotes $37/25000$. The assumptions follow from $I\ge0,c\ge2$. This is a reduction. No sufficient price line for the full diagnostic has been established here.

## Reproduction

The [experiment](../../leanpool/experiment.py) runs the eleven checks here against their logs. They use the Python standard library and the local research code. Every numerical bound uses integer or rational arithmetic. The independent checks in `controls.py` reconstruct the physical threshold unions across 122,880 placements and test every clean-window sign-difference pattern plus the high-pullback indexing. The direct check compares two calculations of the 13,608 placements and the associated prices.

* The accepted Lean 4.36.0 modules are `SignedPlanes.lean` (canonical packet and signed packet), `SevenSupport.lean` (rank-seven support charge), `PairOrbit.lean` (off-diagonal product inequality), and `LowCover.lean` (finite selection arithmetic and the original pooled charge line). They are used in [local.md](local.md), [bits.md](bits.md), [last.md](last.md) and the assembly above.
* Additional accepted pool declarations used include `PooledCost.MaskParity.kernel_projection`, `PooledCost.LowWindows` placement lemmas, `PooledCost.FZeroWindow.every_column`, `PooledCost.FZeroWindow.in_plane` and `PooledCost.PooledColumns.integrate`. Physical and probability arguments and the full aggregation are written proofs with exact finite replays. They are not a Lean proof of the whole result.
* The remaining mathematical problem is a sufficiently small joint price or tail estimate with the real images, carried middle, high and opening, under the original multiplier and shared setup. Separate image costs also remain. This result concerns honest statistical completeness only.
