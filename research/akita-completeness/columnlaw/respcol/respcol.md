# One prescribed row of a response block

The [review](review.md) identifies the rounding and conditioning qualifications for these counts.

Scope: the [direct 30-variable fp32 schedule](../../refs/schedule-catalog.tsv#L94) at 73,231 bytes, the ideal shared setup, and an honest root and query fixed before setup. Nothing here changes the sampler, the setup reuse, the challenge law, the retry budgets, the admission conditions or the proof format. The note asks whether a statement about one prescribed setup row of a response block (blocks 0–5, 10, 11) reaches more cells than the [block-wide selection](../../foldlaw/argument.md), because one physical L3 column needs one specific row per block.

Labels: **Lean** means Lean-checked in the archive. **Archive** means a written proof in the archive. **Proof** means a written proof in this note. **Certificate** means an exact integer computation by a script in this directory. **Experiment** means a sampling experiment. **Inferred**, **conjecture** and **open** mean what they say. Nothing in this note is Lean-checked.

**Errors and gaps found.**

1. **No error** in [foldlaw/argument.md](../../foldlaw/argument.md) or [coverage.py](../../foldlaw/coverage.py).
2. **A pessimism in the checker, not an error.** [coverage.py](../../foldlaw/coverage.py) charges the completion loss of every piece that the layout allows at height $h$, present or not, and the largest possible number of masks. The written proof also holds with the root's own pieces. The difference decides the counts in [section 3](#3-how-many-rows-a-root-can-spoil).
3. **Small mismatch in [uncovered.md](../images/uncovered.md#2-covered-and-uncovered-rows-per-block).** Its gap intervals start where [rows.log](rows.log) says, but end 4 to 7 units later: $h=1$ ends at 3,459 here against 3,463, $h=10$ at 79,168 against 79,175, $h=11$ at 78,670 against 78,676. Nothing depends on it. The response-block rows of its section 3.2 table, which its review could not reproduce, are reproduced exactly by [rows.py](rows.py).
4. **A premise of the request fails.** Every certificate available for a response row is a function of the root alone. Averaging over the column index and the setup therefore does not shrink the uncertified part ([section 4](#4-the-expectation-form)).
5. **The target of the request is not reached.** There is no proof here that certifies more than 288 P cells for every honest root, and no root on which the extended certificate falls back to the present count. No systematic search for such a root among dependent roots was run. Both are stated precisely in [section 8](#8-what-is-proved-and-what-is-open).

## Answers in brief

1. **Prescribed row.** A row $a$ of a response block is certified when the list of sources that can break its image, of at most $2^{\ell(v_a)}$ elements, is paid by one entropy route. Here $v_a=\max(w_a,2w'_a)$, where $w_a$ is the dimension of the part of the block's observations supported on row $a$ alone and $w'_a$ that of its pair-subspace part; $v_a$ lies between $w_a$ and $2w_a$. The routes and the thresholds per $(h,D)$ are in [section 2](#2-certificate-for-a-prescribed-row). The three archive routes pay $v_a\le465$ at $h=1$, $3{,}355$ at $h=5$ and $7{,}797$ at $h=11$ for every $D$, and up to $32{,}250$ at the largest $D$.
2. **Counting.** The projections of the ten rows add up to at most $D+64t$. This is the same budget that the block-wide pruning spends. For the worst root parameters the prescribed-row count is again three rows in blocks 0 and 3 and two rows in the other six: 288 P cells (**certificate**, [rows.log](rows.log)). Prescribing the row does not help in the worst case. It does help for most parameters: [rows.log](rows.log) lists, for every $h$ and $D$, how many rows are guaranteed.
3. **A new route.** If one S1 row of the window carries observations that the other rows do not determine, its base-8 digits can be read from a single response draw, because every mask is a unit modulo 8. This pays a list with the row's full conditional entropy and needs no repeated draws (**proof**, [route D](#route-d-a-private-s1-row)). On the roots with one unit per root row, every response block then keeps at least four rows, and four is attained by an explicit root (**certificate**, [family.log](family.log)). That would be 400 P cells. It is proved only for that family.
4. **Expectation form.** Certification depends on the root only, and each image fills eight columns. One uncertified image is 1.6% of the columns. The only gain from averaging is that the exception may be $2^{-24}$ instead of $2^{-130}$. That raises every threshold by about 26 dimensions and changes no count (**certificate**).
5. **Mask entropy alone.** With the setup fixed, the 110 masks hold at most 14,190 bits. Used against the list they pay $v_a\le3{,}193$ at best, and only if the S1 digits of the block have a large nonsingular minor. A leftover-hash statement costs at least 4,226 bits more than the direct list bound and is never better. Neither reaches a row that the observations determine. In a sampling experiment the image energies with the setup fixed match the reference law in mean, deviation and correlation, also when the row is determined (**experiment**).
6. **Joint version.** The response cells of one column are jointly uniform under the same per-image condition, with the projections taken over the union of the column's response observations and an order chosen from the root ([section 6](#6-the-cells-of-one-column)). The budget inequality carries over. 160 columns have two response cells.

## 1. Setting

Fix a response block $b$ and the early coins. Use the layout of [foldlaw](../../foldlaw/argument.md#which-response-digits-are-available). The block reads 22 response positions. Forty-four S1 rows carry digits of T0 images at these positions, and the other rows are fixed by the early coins. A **piece** is the part of one nonzero T0 image $T_0[i]$ inside the window. It has $n$ slots, $e$ of them at readable positions, lies in one S1 row, and its observation is $g(n)=\lceil 8n/11\rceil$ native groups, that is $256\,g(n)$ field words. Each S1 row holds at most three pieces. [family.py](family.py) rebuilds the pieces with their root rows and checks them against [window](../../foldlaw/coverage.py).

| Symbol | Meaning |
|---|---|
| $z$, $L$, $D$ | all observed words of the block, their span in the dual of the tape, $D=\dim L$ |
| $D_{-r}$ | dimension of the span of the observations of the pieces outside S1 row $r$ |
| $D_A$ | dimension of the span of the observations of the pieces in the S1 rows of a set $A$ |
| $\Lambda(n,e)$ | $256\min\{32g(n),\,3(11g(n)-8e)\}$, the completion loss of a piece |
| $\Lambda_A$, $\Lambda$ | the loss summed over the root's own pieces in the rows of $A$, and over all of them |
| $K$, $h$ | number of S1 rows with a piece that has $e>0$, and the largest $e$ |
| $C(h)$ | $256(24h-g(h))$ |
| $t$ | number of pieces with $n<11$ |

For a setup row $a$ let $Z_a$ be the tape functionals supported on the 64 big entries of row $a$ and on nothing else. Put $P_a=L\cap Z_a$, read in the dual coordinates of [the row test](../../retained/argument.md#row-test), $w_a=\dim P_a$, and let $w'_a$ be the larger of the two dimensions of $P_a$ inside the pair subspaces of the [one-factor case](../../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank). Define
$$
 v_a=\max(w_a,\,2w'_a),\qquad \ell_a=\ell(v_a),
$$
where $\ell(v)=4(v+127)+4+\operatorname{bitlength}\binom{v+126}{127}$ for $v>0$ and $\ell(0)=0$ is the [list exponent](../../foldlaw/argument.md#counting-a-bilinear-image-on-a-grid).

**Facts (archive).** With $L^+=L+SL$ for the 64-shift $S$, the intersection of $P_a$ with a pair subspace and its shift are disjoint inside the projection of $L^+\cap Z_a$, so $v_a\le\dim(L^+\cap Z_a)$. The spaces $L^+\cap Z_a$ for different $a$ are independent, and $\dim L^+\le D+64t$. Hence
$$
 \sum_a w_a\le D,\qquad \sum_a v_a\le D+64t. \tag{1}
$$

## 2. Certificate for a prescribed row

Let $B_a$ be the event that the source $s$ of the block is nonzero, the local L1 response passes, and the map from the fiber of $z$ to $T_2[b,a]$ is not onto $R_{128}$. Let $\alpha=2^{-98}$ for $b\bmod3=0$ and $2^{-129}$ otherwise.

**Theorem 1 (prescribed row).** Suppose one of the following holds for the root.

* **A, one image.** $C(h)-1\ge2(\ell_a+130)$.
* **B, all rows.** $32D-\Lambda-1\ge K(\ell_a+130)$.
* **C, pair or common factor.** The [third foldlaw choice](../../foldlaw/argument.md#two-images-or-a-common-factor) at $h=10$ with $\ell_a$ in place of its list exponent.
* **D, a private S1 row.** For some S1 row $r$ of the window, $32(D-D_{-r})-\Lambda_{\{r\}}-1\ge\ell_a+130$.
* **E, some rows with an unknown offset.** For some set $A$ of S1 rows, $32D_A-\Lambda_A-1\ge(|A|+1)(\ell_a+130)$.

Then the one-proposal mass of $B_a$ is at most $45\alpha+2^{-130}$, and under D at most $2^{-130}$. Outside $B_a$ and on the passing set, on every fiber of $z$, the masks and the early coins, the image $T_2[b,a]$ is uniform on $R_{128}$ if $s\ne0$ and zero if $s=0$.

Every condition is decided by the root, before setup and masks. Routes A, B and C are the archive's with the list of the prescribed row. In B, $\Lambda$ and $K$ are the root's own. Route C is used only in the archive's form, with the checker's loss; its form with the root's own pieces is not defined here and no number uses it. Route D is new. Route E is the archive's one-image experiment with several chosen rows.

*Proof of the list step (**proof**, following the archive).* Given $z$ and the masks, $s$ is fixed and the tape is uniform on a coset of $\ker L$. If the image map is not onto, a nonzero functional of the one output pulls back into $L$. The pullback acts only on row $a$, so it lies in $P_a$. It is $(\lambda s_j)_j$ with one small multiplier $\lambda\ne0$ across the 1,024 entries. If $\lambda$ is nonzero in both small factors, $s$ is the image of a bilinear map on at most $w_a$ coordinates of $P_a$ and 128 coordinates of $\lambda^{-1}$. If $\lambda$ lives in one factor, the pullback lies in $P_a$ inside that pair subspace, which has dimension at most $w'_a$, and the map has second dimension 64 on the pair alphabet of size 256. The [grid count](../../foldlaw/argument.md#counting-a-bilinear-image-on-a-grid) gives at most $3\big(G(w_a,128,16)+2G(w'_a,64,256)\big)\le2^{\ell(v_a)}$ nonzero sources, a list fixed by the root. The block-wide proof takes the first survivors of a pruning and a first nonzero row. For one image neither is needed, and $Z_a$ contains no other row. ∎

*Proof of A, B, C and E (**archive**).* These are the [repeated-draw bounds](../../foldlaw/argument.md#repeated-draws-bound-one-proposal) with the list above. For B, a specified pattern of all readable entries leaves at most $\prod2^{\Lambda(n,e)}$ completions over the root's own pieces, an absent piece contributes no observation, and the number of masks is the root's own $K$. For E, vary the masks of the rows in $A$, add one constant column for the offset of the frozen rows, and use the marginal law of the observations of $A$, which is uniform on $q^{D_A}$ values. The number of draws is at most 45. ∎

### Route D: a private S1 row

**Lemma 2 (**proof**).** Every L2 mask $m_r$ is a unit of $(\mathbb Z/8)[Y]/(Y^{128}+1)$.

*Proof.* Modulo 2 the ring is $\mathbb F_2[Y]/(Y+1)^{128}$, a local ring with residue map $Y\mapsto1$. The mask has 31 coefficients $\pm1$, so its residue is 1 and it is a unit modulo 2. If $mu=1-2x$ then $mu(1+2x+4x^2)=1-8x^3$. ∎

*Proof of D (**proof**).* At a readable position $j$ the low response plane gives $Z_j\bmod16$, hence $Z_j\bmod8$, on the local passing set. Lane by lane in $Y=X^{16}$,
$$
 S_1[r,j]\equiv m_r^{-1}\Big(Z_j-\sum_{r'\ne r}m_{r'}S_1[r',j]\Big)\pmod 8 .
$$
The entries of $S_1[r,j]$ are balanced base-8 digits in $[-4,3]$, so the residue determines them. Fix the masks and condition on the observations $z_{-r}$ of the pieces outside row $r$. These fix $S_1[r',j]$ for every other row at the window positions, and the remaining rows are fixed by the early coins. So each $s$ on the list determines one pattern of the readable entries of row $r$. Given $z_{-r}$ the observations of row $r$ are uniform on a coset of dimension $D-D_{-r}$, and a pattern leaves at most $2^{\Lambda_{\{r\}}}$ completions. With $q^{-n}\le2\cdot2^{-32n}$ for $n\le190464$,
$$
 \Pr[B_a\mid z_{-r},\text{masks}]\le2^{\ell_a}\cdot2^{\Lambda_{\{r\}}-32(D-D_{-r})+1}\le2^{-130}.
$$
The list does not depend on $z_{-r}$ or on the masks, so the bound integrates. ∎

Route D uses one draw, one row and no good-matrix event. It is at its best when the S1 rows are independent, where $D-D_{-r}=D_{\{r\}}$ and a full row gives up to 131,072 bits against 32,768 for route A. It gives nothing when every observation of row $r$ is also determined by the other rows, for example when root rows $i$ and $i+256$ are equal and S1 rows $r$ and $r+11$ coincide on the window.

**Remark (**proof**, same argument with repeated draws).** For disjoint sets $A$ and $C$ of S1 rows one may condition on the observations of $C$, vary the masks of $A$ and freeze the rest: $32(D_{A\cup C}-D_C)-\Lambda_A-1\ge m(\ell_a+130)$ with $m=|A|$ if $A\cup C$ is every live row and $|A|+1$ otherwise. Routes B, D and E are the cases $C=\emptyset$ or $|A|=1$.

### For which root parameters the prescribed row is certified

The table gives the largest $v_a$ paid by routes A, B and C when only $h$ and $D$ are known, as in [coverage.py](../../foldlaw/coverage.py) (**certificate**, [rows.py](rows.py), [rows.log](rows.log)). Route A does not depend on $D$.

| $h$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Route A, every $D$ | 465 | 1,162 | 1,877 | 2,630 | 3,355 | 4,082 | 4,811 | 5,572 | 6,303 | 7,034 | 7,797 |
| Blocks 0, 3 at the largest $D$ | 1,162 | 1,877 | 2,599 | 3,340 | 4,076 | 5,839 | 7,899 | 10,268 | 12,933 | 15,893 | 32,250 |
| Other blocks at the largest $D$ | 1,131 | 1,846 | 2,578 | 3,316 | 4,536 | 6,490 | 8,780 | 11,407 | 14,361 | 14,373 | 30,722 |

So a prescribed row is certified for every root of height $h\ge1$ when its own projection is at most 465 scalars, and for every root with height $h$ when it is below the first line. Height 0 is excluded: in blocks 1, 2, 4, 5, 10 and 11 four images have a single slot at the unreadable first position, a root that feeds the block only through them has $h=0$ and $D\le1024$, and no route of Theorem 1 pays anything. A row with $v_a=0$ is certified at every height. For $h=0$ the archive's column-complement argument gives its rows, chosen by the root, so no count changes. A row has 131,072 scalars. With the root's own pieces, routes B, D and E pay more. A root with a private S1 row that holds two complete images pays $v_a\le32{,}308$ in blocks 0 and 3 and $v_a\le30{,}775$ in the others, where one of the two pieces has only ten readable slots ([family.log](family.log)).

## 3. How many rows a root can spoil

By (1) at most $\lfloor(D+64t)/(v^*+1)\rfloor$ rows can have $v_a>v^*$, where $v^*$ is the largest paid projection. This is the count behind the [pruning](../../foldlaw/argument.md#lists-of-sources-compatible-with-a-rank-failure): asking for the first survivors of a pruning and asking for one prescribed row spend the same budget.

**With $h$ and $D$ only (**certificate**, [rows.log](rows.log)).** For every $h$ and every $D$ the script computes $v^*(h,D)$ and the number of rows that are certified whatever their index. The minimum over $D$ is

| $h$ | 1 | 2 | 3 | 4 | 5 to 11 |
|---|---:|---:|---:|---:|---:|
| Blocks 0, 3 | 7 | 6 | 4 | 4 | 3 |
| Other blocks | 2 | 3 | 3 | 2 | 2 |

This reproduces the archive's three and two rows and shows where they are tight. Blocks 0 and 3 at $h=11$ keep only three rows for $D\in[49466,78654]$ and for a few values up to 78,670 (78,656–78,659, 78,663–78,665, 78,670), four rows for the rest up to the largest $D$, and ten rows for $D\le2677$. The log has every interval. The failing inequality in the worst interval is the archive's own. At $h=11$ and $D=59392$ in blocks 0 and 3, a seventh of $D+5120$ is 9,216 scalars. Route A pays 7,797. Route B with the checker's loss 337,920 and 44 masks pays 8,480. So seven rows may each hold more than is paid.

**No root is known that attains these parameters.** A root with $D=59392$ made of 29 independent complete images has loss zero. Its own routes B and D pay 15,957 scalars, at most three rows can exceed that, and seven rows are certified.

**Roots with one unit per root row (**certificate**, [family.py](family.py), [family.log](family.log)).** Put $M[i,k_i]=1$ on distinct columns $k_i<640$ and zero elsewhere in root row $i$, for any subset of the root rows that feed the block and any placement on setup rows. Then $T_0[i]=U_{k_i}$. The observations are coordinates, pieces are independent, $D$ is the sum of the piece dimensions and $w_a$ is the sum over the pieces placed on row $a$. $P_a$ consists of whole 128-coefficient chunks, so $w'_a=w_a/2$ exactly, $v_a=w_a$, and the shift term is not needed (**proof**: a pair subspace matches coefficient $c$ with $c+64$ inside one chunk, and a coordinate subspace meets it in the pairs it contains). Route D pays with the richest S1 row. On these roots it is at least as large as routes B and E, because a maximum is at least an average. It is at least as large as route A, because a row with a piece of height $h$ and $n$ slots has at least $256(24h-g(n))$ bits and $24h\ge2g(n)-g(h)$ when $g\le8$. It is at least as large as route C, which pays at most the pair rate $\lfloor(2C(8)-1)/3\rfloor=31{,}743$ and is used only at $h=10$, where a row with a piece of height at least 8 gives route D 47,103 (**proof**, from [review.md](review.md)).

For a cap $R$ on the entropy of an S1 row the largest $D$ is found row by row. Sweeping all caps gives the exact maximum, over this family, of the number of rows above the paid projection:

| Blocks | Rows that can fail | Rows kept | Archive keeps | Worst root |
|---|---:|---:|---:|---|
| 0, 3 | 6 | 4 | 3 | all 80 partial pieces and one complete piece in each of the four aligned rows, $D=100352$ |
| 1, 2, 4, 5, 10, 11 | 6 | 4 | 2 | all 84 pieces with at most ten readable slots, $D=100352$ |

In the first root the six setup rows carry 16,640 or 16,896 scalars each. The best rate of Theorem 1 is 65,535 bits and $\ell(16640)+130=68275$. This is the exact inequality that fails for a fifth row, on a concrete root. The log lists the root rows and their placement. In the second root the best rate is 59,391 bits against the same 68,275.

[average.py](average.py) asks the same question for route B alone, with the root's own losses. Its dynamic programme over the number of live rows and $D$ finds at most six rows above the paid projection in blocks 0 and 3 and seven in the others ([average.log](average.log)). The script then tries a placement only for one root per block type, the one that is worst under all the archive's routes, by one greedy pass. For that root in the second type ($D=98816$, paid 14,103) seven rows are impossible for a plain reason: pieces are multiples of 256 scalars, so a failing row holds at least 14,336, and $7\cdot14336=100352>98816$. This is not a search over roots. Under route B alone seven is realised in blocks 1, 2, 4, 5, 10 and 11: the review placed explicit roots, for example $D=51968$ with seven setup rows of 6,656 scalars against 6,654 paid, and there the best of routes A, B and E pays 12,939 (**certificate** by the reviewer, [review.md](review.md); I did not rerun it). So on this family the archive's own routes, read with the root's own pieces, already keep four rows in blocks 0 and 3, since that uses only the upper bound six. For the other blocks the four rows rest on route D and the cap sweep above. The sweep starts at height 1. A one-unit root of height 0 has at most four pieces, so at most four rows with $w_a>0$, and keeps six.

## 4. The expectation form

The [one-column charge](../../directl3/marginal.md) averages over the column index and the initial law. Split the pairs (column, history) into certified and uncertified ones. The charge is at most the certified part plus the mass of uncertified pairs times the price cap $512-a_j$.

* **The uncertified set is fixed by the root.** Conditions A to E use the root only. For a given root an image is certified for every history or for none. One image fills eight consecutive columns, 1.56% of the 512. With the cap as price, one uncertified image costs about 8 price units against a limit of 0.001492. So the average helps only through the price of an uncertified cell, which this note does not bound. [uncovered.md](../images/uncovered.md#4-digit-energy-on-a-coset) bounds it by a comonotone cell.
* **What averaging does buy.** A certified image has an exception. It touches 8 of the 512 columns at a price of at most 512 each, so it adds at most $8\Pr[B_a]$ price units. The [measured slack](../README.md#findings) of the charge is about 100 ppm. With at most 80 response images this allows $\Pr[B_a]\approx2^{-24}$ where the archive asks $2^{-130}$ (**inferred** from that measurement). [rows.py](rows.py) repeats every count with 24 in place of 130. Each threshold rises by 24 to 27 scalars, for example route A at $h=11$ from 7,797 to 7,824, and the guaranteed rows per $h$ do not change (**certificate**, second half of [rows.log](rows.log)). The term $45\alpha$ stays as it is.
* **Counts.** For the worst root parameters the certified P cells are 288 of 1,120, as now. The average over columns is the same number, because every image has eight cells whatever its row. On the one-unit roots the count is 400.

## 5. Mask entropy alone

Fix the whole setup. Then $z$, the S1 digits and every $P_a$ are fixed, and only the masks vary.

**Direct bound (**proof**).** Let $X$ be the matrix over $\mathcal O=\mathbb Z[Y]/(Y^{128}+1)$ of the S1 entries at the readable lanes of the window, one row per S1 row. Suppose $\rho$ rows and $\rho$ lanes give a minor whose determinant has $\pi$-valuation at most 384, with $\pi=1+Y$. Two mask tuples on these rows with the same response digits modulo 16 differ by a vector that the minor sends to zero modulo $\pi^{512}$. Multiplying by the adjugate, the difference is zero modulo $\pi^{128}$, hence modulo 2, so the supports agree. Each response pattern then has probability at most $2^{-98\rho}$ given the other masks, and $2^{-129\rho}$ if the lanes come from positions with all three planes and the determinant is nonzero. Therefore
$$
 \Pr_{\text{masks}}[B_a]\le2^{\ell_a-98\rho}\quad\text{or}\quad2^{\ell_a-129\rho}.
$$
For $\rho=1$ this is the archive's row test. The largest projection paid is (**certificate**, end of [rows.log](rows.log))

| $\rho$ | 2 | 8 | 22 | 44 | 65 | 110 |
|---|---:|---:|---:|---:|---:|---:|
| 98 bits per mask | 0 | 17 | 287 | 785 | 1,279 | 2,354 |
| 129 bits per mask | 0 | 57 | 441 | 1,112 | 1,768 | 3,193 |

**What it needs from the setup.** A minor of size $\rho$ that is nonsingular to low $\pi$-order. For independent uniform digits the entries modulo $\pi$ are independent bits, and a $\rho$ by $n$ bit matrix has rank $\rho$ except with probability at most $2^{\rho-n}$ (**proof** for the bit-matrix step; the transfer to the true digit law of dependent images is **open**). Equal root rows give equal S1 rows, which lowers $\rho$. I have no bound on the setup mass with small $\rho$ for an arbitrary root.

**Limit.** Even at $\rho=110$ the masks pay at most 3,193 scalars, less than route A from $h=5$ on. A row whose projection is in the thousands is out of reach, and a row determined by the observations has $v_a=131072$.

**Leftover hashing (**proof**).** Condition on $z$. The key $U_a$ is uniform on a coset of codimension $w_a$ and independent of the masks. For two mask draws with sources $s\ne s'$, the map $u\mapsto\langle s-s',u\rangle$ on that coset is onto $R_{128}$ unless $s-s'$ is on the list built from $P_a$ with difference alphabets, of exponent $\ell'$. So the collision probability of the image is at most $q^{-128}+\Pr[s=s']+\Pr[s-s'\in\text{list}]$, and the distance of the image from uniform, averaged over the key, is at most
$$
 \tfrac12\sqrt{q^{128}\big(2^{-129\rho}+2^{\ell'-129\rho}\big)} .
$$
This needs $129\rho\ge4096+\ell'+2\cdot130$, which is at least 4,226 bits more than the direct bound $129\rho\ge\ell+130$, and it gives closeness on average where the direct bound gives exact uniformity on good fibers. It is never the better statement. When the observations determine row $a$ the list is everything and the bound is void: without conditioning on $z$ the source depends on the key, the case where [no seeded extractor works](https://eprint.iacr.org/2025/1783).

**A character statement.** With the key fixed, a character of the image is a product over 131,072 coordinates of functions of $Z$ that are periodic modulo 16 or 4,096. Expanding them is the frequency method the archive uses for [low response digits](../../mixed/argument.md#comparison-for-a-whole-group-of-low-digits). I see no way to control $16^{131072}$ frequencies for one fixed key, so this stays **open**.

**Experiment ([maskonly.c](maskonly.c), [maskonly.log](maskonly.log)).** One setup and one S1 witness are fixed and 6,000 mask sets are drawn from the first $2^{98}$ colex supports with signs. The program computes the response of block 0, its three digit planes, the packed source, two images and their eight digit-plane energies. Variant G uses random S1 digits. Variant D fills the T0-fed rows with the digit images of the 64 big entries of row $a$ itself, so that row is a function of what the block observes. The layout is a model, not the physical slot order.

| Variant | Mean, 16 cells | Deviation | Correlation of the two images |
|---|---:|---:|---:|
| Reference | 4,816 | 396.7 | 0 |
| G | 4,815.7 | 396.7 | 0.0034 |
| D | 4,816.7 | 396.4 | 0.0000 |

Over both variants the 32 cell means lie between 4,808.8 and 4,827.2 and the deviations between 387.7 and 401.9. The standard error is about 5 for a cell mean and 0.005 for the correlation. A sum of five cells of the two images has deviation 898 and 877 against 887. So with the setup fixed, including a row that the observations determine, the low moments of the energy over the masks agree with the reference. This is evidence that the missing statement is true. It is not a bound, and it says nothing about tails or about roots built to defeat it.

## 6. The cells of one column

Fix a column and let $(b_t,a_t)$, $t=1..m$, be its cells in response blocks, in an order chosen from the root. By [columns.log](columns.log) $m\le2$: 320 columns have one response cell, 160 have two and 32 have none. The rows $a_t$ are distinct. Let $L_\cup$ be the span of the observations of these blocks, $Z_t$ the functionals supported on rows $a_t,\ldots,a_m$ only, $P_t$ the projection of $L_\cup\cap Z_t$ to row $a_t$, and $v_t$, $\ell_t$ as in section 1 with $P_t$ in place of $P_a$.

**Theorem 3 (joint version, **proof**).** Suppose that for every $t$ one of the conditions A to E holds for block $b_t$ with $\ell_t$ in place of $\ell_a$. Then outside an event of one-proposal mass at most $m(45\alpha+2^{-130})$, on the passing set, on every fiber of the union of the observations, the masks and the early coins, the images with nonzero source are jointly uniform on a power of $R_{128}$ and the others are zero.

*Proof.* The sources of these blocks are fixed by T0 observations and coins, so on a fiber the tuple of images is affine on $\ker L_\cup$. By the [claim of uncovered.md](../images/uncovered.md#31-what-must-be-proved-per-image) it is onto unless, for some $t$ and sign, a nonzero multiple of $s_{b_t}$ lies in $P_t$. The lists are fixed by the root. The entropy routes bound the mass of "$s_{b_t}$ is on a fixed list and the local response passes" for block $b_t$ in the unconditioned experiment. That bound does not depend on which other observations are revealed later. Add the $m$ bounds. ∎

**Budget.** Since $\dim(L\cap Z_t)=\dim(L\cap Z_{t+1})+\dim P_t$, the projections telescope: $\sum_tv_t\le\dim L_\cup^+\le\sum_t(D_{b_t}+64t_{b_t})$ (**proof**; in $t_{b_t}$ the letter $t$ is the number of pieces with fewer than eleven slots in block $b_t$, as in section 1, and the subscript is the cell index). The first image in the order sees functionals supported on both rows, so $v_1$ can exceed its single-block value by up to the whole dimension of the other block. The last image keeps its single-block list or a larger one, because the union can add functionals supported on its row alone. The order should therefore put the block with the larger entropy first.

**Other cells of the column.**

* A cell of block 12 or 13 has a source fixed by the early coins. No setup entropy pays for a list, so it joins the theorem only if its projection is zero, which is a root test. It must then be last in the order. 128 columns have such a cell next to a response cell.
* A cell of blocks 16–28 brings T1 observations on rows 0–3 whose lists depend on $z$. The archive proves its law on its own fiber only. For the pair of F cells see [uncovered.md, section 6](../images/uncovered.md#6-judgement).
* Cells in N blocks have no law.

So a joint law for a whole column is available only under root tests, as before. For the response part of a column Theorem 3 replaces the parity-complement test by the per-image route conditions, taken with the union projections. These are still root conditions, and they can fail for the first image in the order.

## 7. Certified cells per column type

Letters: R response block, T block 23–28, E block 12–13, F block 16–22, N never covered. P cells are R and T. An image has its eight cells in eight columns of one type. A root chooses which rows of a block are certified, so the guarantee inside one type is the number of images of the type beyond the rows that can fail (**certificate**, [columns.py](columns.py), [columns.log](columns.log)).

| Type | Columns | R cells | T cells | Guaranteed inside the type, every root | Same with four rows per response block |
|---|---:|---:|---:|---:|---:|
| FRRT | 96 | 192 | 96 | 24 | 40 |
| EFRT | 32 | 32 | 32 | 0 | 0 |
| EFNT | 32 | 0 | 32 | 0 | 0 |
| FNNRT | 160 | 160 | 160 | 48 | 80 |
| FNRRT | 48 | 96 | 48 | 0 | 0 |
| FFNNR | 16 | 16 | 0 | 0 | 0 |
| FFNRR | 16 | 32 | 0 | 0 | 0 |
| FFNRT | 16 | 16 | 16 | 0 | 0 |
| EFNRT | 96 | 96 | 96 | 32 | 40 |
| Sum over types | 512 | 640 | 480 | 104 | 160 |
| Whole blocks | | | | 288 | 400 |

The sum over types adds per-type worst cases, each against a root that puts its failures in that type, so no single root need attain it; the whole-block line counts cells of guaranteed rows wherever they fall. "Every root" is the archive's count: three rows in blocks 0, 3 and 23–28 and two in the other response blocks. The last column holds for the one-unit roots by section 3 and is a **conjecture** for other roots. For a single column no cell is guaranteed, because the root can spoil the one row it needs. For most root parameters many more rows are certified: the histogram in [rows.log](rows.log) gives, for every $h$, the number of values of $D$ with each count of guaranteed rows.

## 8. What is proved and what is open

6. **Corrections after an independent review ([review.md](review.md)).** The review found no fatal error and reproduced every log. This version restricts the statements to height $h\ge1$, corrects the account of [average.py](average.py) in section 3, and fixes the smaller slips listed in the review. Two harmless slips in cited files that the list above missed: [foldlaw/argument.md](../../foldlaw/argument.md#which-response-digits-are-available) bounds the integer size by $110\cdot31\cdot4$ although S1 rows 0–59 hold radix-128 digits (the right bound, about 125,240, is still far below $q/2$), and [uncovered.md, section 4](../images/uncovered.md#4-digit-energy-on-a-coset) calls the small entries stride-16 components where [frequency/argument.md](../../frequency/argument.md#setting) and `prefix.hpp` use consecutive blocks. Section 3 holds under either convention.

**Proved.** Theorem 1 with route D, the counting inequality (1) for a prescribed row, the joint Theorem 3, the mask-only bounds, and the exact counts of sections 2, 3 and 7.

**Not proved: more than 288 P cells for every honest root.** The count in $h$ and $D$ alone cannot give it, by the gaps in [rows.log](rows.log). With the root's own pieces the question is this.

> **Open inequality.** For every root, every response block and $v^*$ the largest projection paid by conditions A to E: $7(v^*+1)>D+64t$ in blocks 0 and 3, and $8(v^*+1)>D+64t$ in the others.

If it holds, blocks 0 and 3 keep four rows and the others three, 352 P cells. It holds on the one-unit roots, where at most six rows can fail in either type; written with the $64t$ term the largest ratio $(D+64t)/(v^*+1)$ there is 6.61 against 7 in blocks 0 and 3 and 7.31 against 8 in the others ([review.md](review.md)). I know no root that violates it, and no systematic search over dependent roots was run: a delegated search was stopped by the model's safety filter before it produced anything, and it was not redone. For blocks 0 and 3 I also estimated by hand roots with equal root rows at distance 256 or 512, roots whose images share one big field factor, and roots whose pieces are grouped on few images. In each the ratio $(D+64t)/(v^*+1)$ came out between 5 and 7. These estimates have no script (**inferred**).

**Why a proof is missing.** Three effects pull in different directions. Independent S1 rows give route D its full strength. Rows that repeat each other shrink $D$ and are paid by route E on a spanning set. Between them, a root can spread its dimension over 44 rows that each add little beyond the others, and can keep the completion loss of all 128 pieces while $D$ is a third of its maximum. Then B pays $(32D-\Lambda)/44$, D pays the small private part, and A pays $C(h)/2$. As abstract numbers, all three can meet near 32,768 bits with $D+64t$ near 60,000, which is the archive's gap. Whether real pieces can do that is a question about the rank function $A\mapsto D_A$ of an honest root together with the piece losses. A proof needs a lower bound on the best of A to E over all such rank functions. The method loses entropy at one place: the list is paid by setup entropy divided by the number of masks to remove, and only route D removes one mask with one draw.

**Also open.** The price of an uncertified cell, the setup mass with small $\rho$ in section 5, and any law for a row that the observations determine.

## Papers

IACR Graphify, snapshot `dae075a2…`, 28,217 papers in the keyword index. I ran six keyword searches and seven claim-graph searches with generic terms: rejection sampling completeness with a dependent witness (with variants); abort probability when the masked response depends on a public matrix; leftover hash lemma with structured, correlated or seed-dependent keys; list size of bilinear images on a short grid; points of determinantal or Segre varieties with coordinates in a small set; min-entropy of a sparse ternary challenge times a short vector modulo a power of two; uniformity of an inner product of digits with a uniform ring vector under linear leakage. I read the returned abstracts and matched claims, not the papers.

* **Rejection sampling with a dependent witness.** The library returned no completeness analysis in which the witness of a later fold depends on the setup that the response is checked against. [On Rejection Sampling in Lyubashevsky's Signature Scheme](https://eprint.iacr.org/2022/1249) gives run-time lower bounds and a Rényi analysis for a fixed secret. [Simple Amortized Proofs of Shortness](https://eprint.iacr.org/2017/759) and the survey [2024/1287](https://eprint.iacr.org/2024/1287) state the retry cost $1/\varepsilon$ for a success probability that does not depend on the witness. [Compact Lattice Signatures via Iterative Rejection Sampling](https://eprint.iacr.org/2024/2052) and [2026/1991](https://eprint.iacr.org/2026/1991) iterate rejection steps. None of the returned claims treats a witness built from digits of the public matrix.
* **Leftover hashing with structured keys.** [Leftover Hash Lemma(s) Over Cyclotomic Rings](https://eprint.iacr.org/2025/1080) needs the matrix uniform and independent of the input and allows leakage on the input. [2026/862, Lemma A.3](https://eprint.iacr.org/2026/862) proves a leftover hash lemma for one structured matrix family with Gaussian inputs. [Leftover Hash Lemma, Revisited](https://eprint.iacr.org/2011/088) and [Inverted Leftover Hash Lemma](https://eprint.iacr.org/2017/507) concern an independent seed. None allows the source to depend on the key, which is the case of a determined row. Section 5 uses only the collision form with a key on a coset.
* **Lists for bilinear images.** [Improved GGM Witness-Encryption Bypassing Rank Gap](https://eprint.iacr.org/2026/2995) bounds the probability of a fixed affine bilinear equality for a uniform vector and a short-grid vector by the grid min-entropy of a matrix image plus $1/p$. This is the single-equation form of the list count. It does not bound the number of grid points of a rank-one image, which the archive gets from the Segre degree. The searches on list decoding returned code and lattice list bounds ([2016/753](https://eprint.iacr.org/2016/753), [2026/2056](https://eprint.iacr.org/2026/2056)) that do not apply. The searches on determinantal varieties returned dimension results for multivariate schemes ([2026/2452](https://eprint.iacr.org/2026/2452)) and no grid count.
* **Uniformity on a fiber.** [On the Hardness of Module-LWE with Short Distributions](https://eprint.iacr.org/2022/472) proves that $Cz$ is uniform on the module generated by the entries of a fixed $z$ for uniform $C$. This is the unconditioned form of "a nonzero short source gives a uniform image". [Ring/Module LWE under Linear Leakage](https://eprint.iacr.org/2023/826) treats linear leakage on the secret, with a fresh matrix.
* **Mask min-entropy.** The search returned commitment min-entropy statements for uniform binary vectors ([2024/411](https://eprint.iacr.org/2024/411)) and nothing on sparse signed challenges modulo a power of two. Lemma 2 and the $\pi$-adic step are elementary and are proved here and in [foldlaw](../../foldlaw/argument.md#why-the-low-digits-suffice).

## Files

| File | Content |
|---|---|
| [rows.py](rows.py), [rows.log](rows.log) | largest paid projection per $(h,D)$, guaranteed rows, gaps, the same with exponent 24, mask-only thresholds |
| [family.py](family.py), [family.log](family.log) | one-unit roots: cap sweep for route D, worst roots with placement and failing inequality |
| [average.py](average.py), [average.log](average.log) | route B alone on the same roots, by dynamic programming |
| [columns.py](columns.py), [columns.log](columns.log) | column types, response cells per column, guaranteed cells |
| [maskonly.c](maskonly.c), [maskonly.log](maskonly.log) | fixed setup, varying masks: energy moments of two images |
| [replay.sh](replay.sh) | recomputes every log |
| [review.md](review.md) | independent review of this note: findings, repairs, what was confirmed |

The Python scripts import [foldlaw/coverage.py](../../foldlaw/coverage.py) and need no package. `rows.py` takes about four minutes.
