# Why 174 inner T2 images have no law for an arbitrary root

Scope: the [direct 30-variable fp32 schedule](../../refs/schedule-catalog.tsv#L94) at 73,231 bytes, the ideal shared setup, and an honest root and query fixed before setup. Nothing here changes the protocol or the proof. This note explains why the [126-image result](../../foldlaw/argument.md) stops where it does, and asks what a statement about one physical column could add for the [one-column charge](../../directl3/marginal.md).

Labels: **Lean** means Lean-checked in the archive. **Archive** means a written proof in the archive. **Here** means proved in this note. **Measured** means computed for this note by scratch scripts that are not stored in the archive, with exact integers unless stated. **Inferred** and **guess** mean what they say.

**Errors and gaps.** I found no error in the archive files I read. One premise of the request fails: the observations are not linear in single setup rows ([section 1](#1-where-the-cells-of-one-column-come-from)).

## Answers in brief

1. The 126 images are whole blocks 12, 13 and 16–22, three rows in blocks 0, 3 and 23–28, and two rows in blocks 1, 2, 4, 5, 10 and 11. In partly covered blocks the covered rows are chosen from the root, not fixed indices. The other rows there fail one of two counting checks. Blocks 6–9, 14, 15 and 29 have no universal law because the data that fixes their source also fixes setup rows. See [section 2](#2-covered-and-uncovered-rows-per-block).
2. A column tuple is jointly uniform on a fiber of the union of its local observations if one list condition holds per image, with the dual space taken over the column's own rows. The union can only enlarge these spaces. For arbitrary roots it can determine a whole setup row, and then no source entropy pays for the list. See [section 3](#3-one-column-on-the-union-of-local-fibers).
3. On a coset of codimension $c$ the digit energy lies below, in convex order, a sum of independent digits with $c$ merged weights plus at most $128c$. Both effects are attained. Linear observations remove whole small CRT factors. One lost factor doubles a cell's variance and keeps its mean. See [section 4](#4-digit-energy-on-a-coset).
4. When the local observation determines the image's setup row, no list argument can work. A leftover-hash argument with the setup row as key does work when the source law does not depend on that row. A concrete family in blocks 24–28 shows this. Block 14 and the suffix blocks have no such exposure for arbitrary roots. I found no honest family that makes two images of one column equal or correlated. See [section 5](#5-exposures-for-the-uncovered-blocks).
5. The existing method proves no additional image for arbitrary roots. Marginal coverage stays at 1,008 of 2,400 cells. A joint law inside a column is proved here only for the 720 cells of the nine fixed-source blocks. See [section 6](#6-judgement).

## 1. Where the cells of one column come from

Image $u=10b+a$ puts digit plane $d$ in slot $3312+8u+d$ ([reference §3](../../reference/argument.md#3-a-way-to-expose-less-setup-for-any-root)). Its column is $j=(240+8u+d)\bmod512$. Hence $d=j\bmod8$ and $u\equiv\lfloor j/8\rfloor-30\pmod{64}$, as in [bandIndex](../../variance/RowPairs.lean) (**Lean**). Column $j$ holds plane $d$ of $u_0,u_0+64,\ldots\le299$, where $u_0=(\lfloor j/8\rfloor-30)\bmod64$. Columns 240–511 and 0–79 have five images, and columns 80–239 have four (**here**, checked by enumerating all 2,400 cells).

The rows are $a_i=(u_0+4i)\bmod10$. They are distinct and **all have the parity of $u_0$**. A five-image column uses every row of its parity class. A four-image column misses row $(u_0+6)\bmod10$ (**here**). This sharpens [uniqueOutput](../../variance/RowPairs.lean). The blocks are $b_i=\lfloor(u_0+64i)/10\rfloor$, six or seven apart.

Call blocks 12, 13 and 16–22 fixed-source (F), blocks 0–5, 10, 11 and 23–28 partly covered (P), and blocks 6–9, 14, 15 and 29 never covered (N).

| Cells per column | F | P | N | Columns |
|---:|---:|---:|---:|---:|
| 4 | 1 | 3 | 0 | 96 |
| 4 | 2 | 1 | 1 | 32 |
| 4 | 2 | 2 | 0 | 32 |
| 5 | 1 | 2 | 2 | 160 |
| 5 | 1 | 3 | 1 | 48 |
| 5 | 2 | 1 | 2 | 16 |
| 5 | 2 | 2 | 1 | 128 |

Every column has one or two F cells. In all, 720 cells lie in F blocks, 1,120 in P blocks (288 of them covered) and 560 in N blocks (**here**).

**The observations are not linear in single rows.** $T_0[i]=\sum_kM[i,k]U_k$ reads all ten T2 rows and the tail at once ([retained](../../retained/argument.md#one-block-at-a-time)). $T_1$ reads big entries 0–255, which are rows 0–3 together ([frequency](../../frequency/argument.md#setting)). B0 and D0 read entries from 256 upward, so they read rows 4–9. A1, B1, D1, D2 and the lower compression reads stay below 256 ([reference §4](../../reference/argument.md#4-a-second-exposure-for-full-support)). The binary chains read the first 32 big entries, all in row 0 ([fifteen](../../fifteen/argument.md#exposing-just-the-data-needed-by-this-block)) (**archive**). Rows stay independent only under observations supported on one row. The usable replacement is the row criterion over the column's rows in [section 3](#3-one-column-on-the-union-of-local-fibers).

## 2. Covered and uncovered rows per block

The third column counts the T0 images whose eleven S1 slots meet the S1 rows feeding the block (**here**, from the [layout](../../retained/argument.md#one-block-at-a-time)).

| Blocks | Source | T0 images | Rows with a law | Why the other rows have none |
|---|---|---:|---|---|
| 12, 13 | E1 of S1 rows 0–63 (Z0 and E0) | 0 | all ten ([exterior](../../exterior/argument.md#which-images-are-covered)) | none |
| 16–22 | T1 of S1 rows 4–60 | 0 | all ten (same) | none |
| 0, 3 | Z1 response at 22 positions | 128 | three: the first survivors of pruning at $k=8$, in a root-only order ([foldlaw](../../foldlaw/argument.md#lists-of-sources-compatible-with-a-rank-failure)) | Up to seven rows are pruned because their projected observation exceeds $v=\lfloor(D+64t)/8\rfloor$. These are genuine candidates for rank loss. The remaining survivors were not attempted, because the entropy check at $k=7$ has gaps, for example $h=5$, $D\in[20932,26624]$ and $h=11$, $D\in[49466,78676]$. |
| 1, 2, 4, 5, 10, 11 | same | 128 | two, at $k=9$ | Same reasons. At $k=8$ there are gaps, for example $h=1$, $D\in[2960,3463]$ and $h=10$, $D\in[51160,79175]$. |
| 23–28 | T1 of S1 rows 60–108, which hold E0 and T0 digits | 82 (block 23), 210–211 | three ([frequency](../../frequency/argument.md#choose-three-rows-before-seeing-the-images)) | Pruning at $k=8e-2$ units deletes rows with a larger projection. Inequality (2) leaves three survivors but not four (see below). |
| 6–9 | Z1 response at positions that meet the nonlinear suffix of S1 row 109 (positions 128–194) | 128 | none universally. All ten under the [root tests](../../response/response.md#tests-on-the-root). | The source is fixed only after exposing B0, D0, the L0 response relation and both binary stages. B0 reads row $a$, and the binary chains read row 0. The archive bounds the pullback space by 4,599 dimensions (fresh case) or 511 (repeated inputs) and pays with two mask draws at an anchor: a T0 image with at least eight of its eleven S1 slots in one row. A root without such a pattern has no bound. |
| 14 | E1 of S1 rows 64–95 | 710 | none universally. All ten for a spanning tail or rank one ([overlap](../../overlap/marginals.md#six-unresolved-blocks-for-restricted-roots)). | 710 T0 images exceed the 640 big entries of rows 0–9. With a zero tail at full rank, the observation determines every T2 setup row ([section 5.2](#52-block-14)). |
| 15 | E1[96..109], T1[0..3] and half of T1[4] | 315 plus suffix products | none universally. All ten under $G$ ([fifteen](../../fifteen/argument.md#rank-test)). | E1[109] needs the suffix, fixed only through the binary chains. This costs $C=6646$ extra dimensions (4,599 for constant-polynomial roots) and, in the row-0 case, an enumeration of $2^{8192}$ bit patterns. The rank test $r_{640}+t+d\le8e$ can fail. |
| 29 | Half of T1[108], T1[109], quotients and bits of A1, B1 and D1 | 35 plus all L1 products | none universally. Rows 4–9 under the [boundary test](../../response/boundary.md#six-outputs-with-a-root-test). Rows 0–3 under $G$ or the [listed classes](../../unseen/argument.md#claim-and-scope). | For rows 0–3 the bits come from products that read rows 0–3, so the source is a nonlinear function of the row its image multiplies. Rows 4–9 need repair of entries 256–639 and a spanning tail. In the [rank-two example](../../response/boundary.md#why-the-rank-condition-matters), S1 rows 97 and 108 coincide, so T1[108] equals T1[97] and the source loses entropy. |

The gap intervals come from running the formulas of [coverage.py](../../foldlaw/coverage.py) with $k-1$ in place of $k$ (**measured**). The script itself asserts that some gap exists at $k-1$ ([checks.log](../../foldlaw/checks.log)). These are failures of the estimate. The archive exhibits no rank loss there.

**Four rows in blocks 23–28.** Keeping four rows needs $r+t<7(8\max(1,d)-1)$ or $r-c<3(8e-1)$, by the deletion count of [selectThree](../../frequency/Frequency.lean). I scanned all integer tuples that satisfy the hypotheses of [threeRows](../../frequency/Frequency.lean) (**Lean** for three rows), with $c\le r\le422$. 1,323 tuples violate the four-row bound, for example $n=2$, $d=1$, $t=2$, $r\in[47,53]$ and $n=9$, $d=4$, $t=6$, $r\in[211,253]$, $c\in[96,160]$ (**measured**). The three-row version has no violation, and five rows have 57,376. Whether an honest root attains such a tuple is open.

The archive's examples of dependent images link images of one block or one setup row. Two images of one row satisfy $u\equiv u'\pmod{10}$. In one column they also satisfy $u\equiv u'\pmod{64}$, so they would be equal. Hence those links never fall in one column (**here**). Examples are the [ten outputs of block 15 that vary together](../../families/setup.md) and the [thirty images from two ring elements](../../variance/projection.md).

## 3. One column on the union of local fibers

### 3.1 What must be proved per image

Fix column $j$ with images $(b_t,a_t)$, $t=1..m$, in an order chosen from the root. Let $O$ be the union of the local observations that fix the sources $s_{b_t}$, together with the independent coins. Each is linear in the tape once the earlier ones are fixed, so a fiber of $O$ is a coset of the kernel of the span $L$ of their linear parts. Let $Z_t$ be the tape functionals supported only on rows $a_t,\ldots,a_m$, with no other row and no tail. Write $P_{t,\sigma}=p_{a_t,\sigma}(L\cap Z_t)$ with $p$ as in the [row test](../../retained/argument.md#row-test).

**Claim (here).** Take a fiber of $O$ on which, for every $t$ with $s_{b_t}\ne0$ and both small CRT signs $\sigma$, no $\lambda\ne0$ has $\lambda s_{b_t,\sigma}\in P_{t,\sigma}$. On that fiber the images with nonzero source are jointly uniform on $R_{128}^{m'}$, and the rest vanish.

*Proof.* On the fiber the tuple is affine on $\ker L$. Suppose it is not onto. Then a nonzero output functional pulls back into $L$. Take its first nonzero coordinate $t$. The pullback is supported on rows $a_t,\ldots,a_m$, so it lies in $L\cap Z_t$. Only image $t$ acts on row $a_t$, so the projection is $\lambda s_{b_t,\sigma}$ for some sign with $\lambda\ne0$. This contradicts the hypothesis. Translation in the kernel then gives the uniform law, as in [uniformGroup](../../families/Uniform.lean). ∎

So the obligation per image is a bound $\varepsilon_t$ on the mass of the list event above, with the list fixed before the entropy it uses. For observations made of T0 alone, $\dim(L\cap Z_T)=1024R_{I_\cup}(T)$ by [rank-nullity](../../shifts/argument.md#counting-eligible-t2-rows-by-local-rank). The projection onto row $a_t$ has dimension $1024\Delta_t$, where $\Delta_t=R_{I_\cup}(T_t)-R_{I_\cup}(T_t\setminus\{a_t\})$ (**archive** for the identity, [rowIncrement](../../retained/RowSpace.lean) **Lean** for the bound). $\Delta_t$ is the dimension of the projection of the row-space vectors of $M_{I}$ supported on $T_t$, so it can only grow with $I$ (**here**). The lists stay root-determined for T0 observations. For T1 blocks the choice-1 lists depend on $z$, so only the root-determined choice 2 survives the union unchanged.

### 3.2 How large a projection each source can pay for

One T2 setup row has 131,072 scalars. The table gives the largest row projection each archive estimate certifies, from the formulas in [foldlaw](../../foldlaw/argument.md#counting-a-bilinear-image-on-a-grid) and [frequency](../../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) (**measured**).

| Source | Certified projection, scalars |
|---|---:|
| Response block, one-image route, $h=1,5,11$ | 465, 3,355, 7,797 |
| Response block, all-rows route at the largest $D$, $h=1,5,11$ | 1,131–1,162, 4,076–4,536, 30,722–32,250 |
| T1 block, $e=1,4,8,12,16$ | 6,144, 30,720, 63,488, 96,256, 129,024 |
| Full row | 131,072, list bound $2^{526250}$ |

If $P_{t,\sigma}$ is the whole row, every source is on the list, and no entropy bound helps (**here**). A T1 source has at most $16384\log_2q<524288$ bits. At $k=128$ the T1 estimate $(q^{128}+2q^{64})16^{1024k}q^{-1024e}$ exceeds $2^{4096}$ for every $e\le16$.

### 3.3 How large the union gets

There are 128 T0 images per response block, 710 for block 14, 315 for block 15, 82 for block 23, 210–211 for blocks 24–28 and 35 for block 29. The union per column has 282 to 876 images. It is at most 320 in 128 columns, between 321 and 640 in 304, and above 640 in 80 (**here**). The 80 are the columns with block 14.

Now take a root in general position on the first 640 columns with a zero tail, and count only T0 (**inferred**; the T1 increment adds at most 16 units on rows 0–3 per T1 block of the column). A single response or T1 block has $|I_b|\le211<576$, so every row has $\Delta=0$ on its own block. The whole column has zero decrement only if $|I_\cup|\le640-64m$, which holds in 128 of 512 columns. The four-image columns in groups 14–21 have $|I_\cup|=413$. There the first image in the order has $\Delta=58$ units, or 59,392 scalars, and the others have none. A T1 block with $e\ge8$ can pay for that. A response block cannot. With $|I_\cup|>640$ every row is determined.

Conditioning on a subset of the column does better. The largest subsets whose own union leaves them jointly uniform, without suffix blocks, cover 1,776 of 2,400 cells (**inferred**). So for arbitrary roots the exception does not stay negligible as $D$ grows to the union. It stays negligible exactly when every $\Delta_t$ is within the allowance in section 3.2.

### 3.4 A root-only test that makes the union harmless

**Parity-complement test (here).** Take the column's cells in blocks 0–5 and 10–14. Their sources are fixed by T0 and coins alone. Suppose the columns of $M_{I_\cup}$ outside the rows of these cells span its column image in both big CRT factors. Then $L\cap Z_t=0$ for every $t$, and these cells are jointly uniform without any list. A cell in blocks 16–28 brings T1 functionals on rows 0–3 into $L$. Then rows 0–3 must also be left out of the spanning set, which needs a nonzero tail. Every response-only union in general position passes, because $|I_\cup|\le128k\le640-64k$ for $k\le3$ cells. Block 14 never passes without a tail. The test contains the [tail test](../../exterior/argument.md#which-images-are-covered) as a special case. Its frequency on honest roots is unknown. Non-image column data still need the universal bounds of [statement 1](../README.md#what-remains-for-an-arbitrary-root).

## 4. Digit energy on a coset

Let $X\in\mathbb F_q^N$ be uniform on $x_0+V$ with $\operatorname{codim}V=c$, where $N=128m$ words. Let $w_k=1$ for logical index $k\equiv0\pmod4$ and $w_k=2$ otherwise, from [pack](../../law/prefix.hpp#L31). Let $E=\sum_kw_k\delta_d(X_k)^2$, where $\delta_d$ is the balanced base-16 digit.

**Theorem (here).** There are an information set $S$ with $|S|=N-c$, weights $W_l\ge w_l$ for $l\in S$ with $\sum_lW_l=\sum_{k\text{ nonconstant}}w_k$, and a constant $K\le64\sum_{k\text{ constant}}w_k\le128c$, such that for every convex $g\ge0$
$$
 \mathbb E\,g(E)\le\Big(\tfrac{2^{32}}q\Big)^{N-c}\,\mathbb E\,g\Big(K+\sum_{l\in S}W_l\,\delta_l^2\Big),
$$
where the $\delta_l$ are independent and uniform on $[-8,7]$.

*Proof.* On $V$ the coordinates in $S$ are free and uniform, and every other coordinate is affine in them. Pick $l\in S$ and condition on the other free words. Let $D_l$ be the dependent words with a nonzero coefficient on $X_l$. Each is a bijective affine function of $X_l$, so it is uniform. With $W=w_l+\sum_{D_l}w_k$, Jensen's inequality gives
$$
 g\Big(C+\sum_iw_iA_i\Big)\le\sum_i\frac{w_i}{W}\,g(C+WA_i).
$$
All $A_i=\delta_d(\cdot)^2$ have the same law, so the conditional expectation is at most $\mathbb E\,g(C+WA)$, which is convex in $C$. No other word involves $X_l$, so $C$ depends only on the remaining free words. Remove $l$ and $D_l$ and repeat. Coordinates with no free variable are constant and contribute at most $64w_k$. Finally compare uniform words with the digit grid at the density of [reference §5](../../reference/argument.md#5-cost-of-the-hidden-digits). ∎

Both effects are attained. Fixing $c$ weight-two words at $-8\cdot16^d$ adds exactly $128c$. A relation $X_1=X_2$ merges two weights exactly.

**Linear observations lose whole factors.** The small T2 entries are the stride-16 components of big entries ([row4](../../row4/rank.md)), so every $R_{2048}$-linear observation is $R_{128}$-linear on them. On a fiber the image tuple ranges over a coset of an $R_{128}$-submodule $V_+\times V_-$, so $c$ is a multiple of 64 (**here**). The shift bound is then useless, since $128\cdot64=8192$ exceeds the cell mean 4,816. The merging is what matters. Suppose one small factor of an image is tied to the others while the other factor stays free. Then $x_k+ix_{64+k}=p_k$, so each pair $(x_k,x_{64+k})$ is uniform on a line, independently over $k$. The merge is $k\leftrightarrow64+k$ with $W=2$ or 4. The mean is unchanged, and the cell standard deviation rises from 396.7 to 561.0 as the variance doubles. If an image loses both factors, only its marginal law is left. Nonlinear observations (suffix, bits) give no coset at all.

**Effect on one column.** The table gives the stop-loss $\mathbb E(S-t)_+$ of a five-cell column, with $t$ above the mean 24,080 (**measured**: exact integer laws, column sums in fixed point at $2^{-60}$).

| Column law | sd | +1,000 | +2,000 | +3,000 | +4,000 |
|---|---:|---:|---:|---:|---:|
| Five independent cells | 887 | 58.7 | 4.01 | .102 | .00092 |
| One cell with a tied factor | 972 | 78.0 | 7.60 | .332 | .0062 |
| Two cells with a tied factor | 1,050 | 97.2 | 12.3 | .784 | .025 |
| Four independent cells, one arbitrary | — | 135 | 24.2 | 2.59 | .161 |
| Three independent cells, two arbitrary | — | 223 | 63.2 | 13.0 | 1.91 |
| Five equal cells | 1,983 | 394 | 168 | 60.5 | 18.3 |

An arbitrary cell has the reference marginal and the comonotone coupling with the rest, the worst case for every convex cost given those laws. A rank failure of known shape is cheap. Unknown dependence of even one cell is not.

## 5. Exposures for the uncovered blocks

### 5.1 T1 blocks 23–28

The smallest exposure that fixes the source is the T0 images meeting the nine S1 rows together with the T1 slices $y$ of 16,384 words. For $a\ge4$ only T0 acts on row $a$. The image is uniform on the fiber when $R_{I_b}(\{a\})=0$, and the list certifies it when $R_{I_b}(\{a\})\le8e-2$ units. For $a\le3$ the T1 increment is added.

**A family the method misses.** For $b\in\{24,\ldots,28\}$ and $a\ge4$, set $M[i,64a+(i\bmod64)]=1$ for $i\in I_b$ and every other digit of $M$ to zero. Then $T_0$ determines $U_a$ and $R_{I_b}(\{a\})=128>126$, so the list estimate fails even at $e=16$. The image is still uniform. Given $U_a$, the nine S1 rows are fixed, and $U_0,\ldots,U_3$ are unobserved. If those rows have full rank in both big factors, $y$ is uniform on $\mathbb F_q^{16384}$ and independent of $U_a$. The map $s\mapsto\langle s,U_a\rangle$ is universal, because a nonzero short difference is a unit. The leftover hash lemma gives distance at most $\tfrac12q^{-8128}$ from uniform, jointly with $U_a$ (**here**). Twice the rank-deficiency mass must be added; I did not compute it (**inferred** small).

**Proposed exposure.** Expose $T_0[I_b]$ and the whole row $U_a$, and require the T1 slice maps to keep full rank over that space. If they lose rank, the source law depends on $U_a$ through its offset and the step fails. Seed-dependent sources have no generic extractor ([2025/1783, p. 2](https://eprint.iacr.org/2025/1783)).

### 5.2 Block 14

The partial openings read whole S1 rows, so the source needs all 710 T0 images of rows 64–95 (**inferred** from the layout). A zero-tail root of rank 640 then determines all ten setup rows, and every image of block 14 is a function of the observations, $z$ and the opening point. No linear exposure leaves freedom in the row. A source of 16,384 words has fewer bits than a full-row list, so no entropy pays. The source reads $U_a$ through the digits of $T_0$, so a hash argument would have a seed-dependent source. Only root tests work: the tail, rank one, or the parity test of section 3.4 with a tail.

### 5.3 Blocks 6–9, 15 and 29

The minimal exposure is the archive's: T0, B0, D0, the L0 response relation and both binary stages, plus the T1 and L1 products for blocks 15 and 29. The extra dual dimension is small next to a row. The obstruction is entropy at low $h$, together with the anchor or rank tests needed to repair the variation on the tail. A column needs only its own row $a_i$, so the anchor test could be asked for that row alone instead of all ten. That gives a cheaper root test, not a universal proof. For rows 0–3 of block 29 the source is seed-dependent by construction.

### 5.4 Equal or correlated images in one column

Equal sources do not make images dependent. In the rank-two example, blocks 27 and 29 share the digits of $T_1[97]=T_1[108]$. Their images multiply different, independent rows, and blocks 27 and 29 never share a column anyway, because blocks in a column are six or seven apart. Dependence needs an observation that couples two of the column's rows and also fixes the sources. Zero sources give zero cells, which are cheaper than the reference cell. I found no honest family with a correlated pair of cells in one column. My guess is that none exists, because it would need digits of products to line up with a linear relation between independent setup rows.

## 6. Judgement

For arbitrary roots the existing method yields no further image. The counting is at its limit in three places. Keeping one more response row leaves gaps. The four-row analogue of threeRows has 1,323 violations. A row determined by the observation puts every source on every list.

Marginal coverage stays at 1,008 of 2,400 cells (42%). A joint law inside a column is proved here only for the 720 F cells (30%). Two F cells share a column in 208 columns, and one F cell sits alone in each of the other 304. Two F cells in one column are 64 images apart, so their rows are $a$ and $a+4\bmod10$, and at most one lies in rows 0–3. F sources depend on the setup only through rows 0–3. So the F cell whose row lies in 4–9 multiplies a row that nothing else in the pair reads. Its image is uniform and independent of its partner, and the partner has the [exterior law](../../exterior/argument.md#which-images-are-covered) (**here**, unconditional on T0).

Root tests reach further. A spanning tail gives marginal laws for 240 images, 1,920 cells (80%), and the parity test would make the response-block part of them joint inside a column. A root in general position puts 1,776 cells (74%) in jointly uniform subsets (**inferred**).

Section 4 sets the priority. One arbitrary cell multiplies the stop-loss at +2,000 by six. So the next step is joint statements per column, not more marginal images. The leftover-hash route of section 5.1 is the one new tool that reaches rows determined by T0. It needs a source law independent of the revealed row.

## Papers

IACR Graphify, snapshot `dae075a2…`, cohort of 12,001 papers. I ran eight claim-graph searches on: leftover hashing with a correlated key; inner products of gadget decompositions with a uniform ring element; comonotone convex-order bounds; digit laws on affine subspaces; reuse of one matrix for a commitment and its decomposition (twice); seed-dependent extractors; and joint laws of several short inner products.

* [Leftover Hash Lemma(s) Over Cyclotomic Rings, Theorem 2, p. 7](https://eprint.iacr.org/2025/1080) allows leakage that depends on the input, but needs the matrix uniform and independent of it. Section 5.1 meets this only because the source is independent of $U_a$.
* [Seedless Condensers for Efficiently Samplable Sources, p. 2](https://eprint.iacr.org/2025/1783) shows that for any seeded extractor some seed-dependent source of min-entropy $n-v$ fixes $v$ output bits. This is why block 14 and rows 0–3 of block 29 need a structural argument.
* The comonotone convex-order bound in section 4 is standard probability. The library returned no record for it.

## Review

A second reader checked this note against the archive. Read the sections above with these corrections.

* **Section 1.** T0 reads all ten rows and the tail, and T1 reads rows 0 through 3. The parity of the rows in one column holds, and the 720, 1,120 and 560 split reproduces. The sentence that B0 and D0 read only rows 4 through 9 is wrong for B0. By [the response note](../../response/response.md) B0 reads big addresses 0 through 1,407, which includes rows 0 through 3. The range of D0 was not checked.
* **Section 3.** Confirmed, including the unions of 282 to 876 images and the 59,392 scalars at 413 images. Eighty five-image columns also have a union of 413.
* **Section 4.** The convex-order statement and the bound $128c$ hold. The claim that one lost field factor doubles a cell's variance is wrong as a law. The tie between the two halves goes through $\sqrt{-1}\bmod q$, and in 400,000 sampled words the squared digits of the two halves had correlation below 0.004. The figure 561.0 and the two tied-factor rows of the stop-loss table are upper bounds only.
* **Section 5.1.** The arithmetic holds. The bound is conditional on full rank of nine S1 rows in both big factors, whose probability is not computed. It averages over the source and is not a law on a fiber.
* **Not reproduced.** The 1,323 and 57,376 tuple scans, the gap intervals and the response-block rows of the table in section 3.2 have no stored script. The list bound $2^{526250}$ does not follow from the stated formula, which gives about $2^{528384}$ at $k=128$.
* **Section 6.** The joint law for the 720 cells is a statement about pairs in 208 columns and the existing marginal law in the other 304. It needs nonzero sources and inherits the earlier rank exception. The factor six for one arbitrary cell is a comonotone worst case that is not shown reachable.
