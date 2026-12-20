# Review of respcol.md

Reviewer's scope: [respcol.md](respcol.md) as it stood at 13:25 (35,412 bytes), its five scripts and logs, and the parts of [foldlaw/argument.md](../../foldlaw/argument.md), [coverage.py](../../foldlaw/coverage.py), [uncovered.md](../images/uncovered.md), [retained/argument.md](../../retained/argument.md#row-test), [frequency/argument.md](../../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank), [law/prefix.hpp](../../law/prefix.hpp), [moving/history.hpp](../../moving/history.hpp), [refs/stream.rs](../../refs/stream.rs), [denseb/masks.py](../../denseb/masks.py) and the challenge configuration under `independent/sources/akita-challenges/src/config.rs` that it cites or depends on. I took the archive facts that respcol cites as black boxes (the grid count, the 64-shift disjointness, the repeated-draw bound, the row criterion) and did not re-derive them.

Labels used for my own claims: **written proof** (an argument written in this review), **computational check** (a script I ran, outputs in a scratch folder, nothing written here), **opinion**.

## Errors and gaps

No fatal error found. Route D, Lemma 2, the list step, inequality (1), Theorem 3 and the mask-only bounds hold as stated, up to the precision issues below.

### Minor, repairable

1. **Height 0 is not covered, but two statements say "every root".** Location: section 2, "So a prescribed row is certified for every root when its own projection is at most 465 scalars"; the section 3 counts "for every h", and the [family.py](family.py) sweep, which starts at `caps[1:]` and so skips the zero cap.
   Why it is wrong: in blocks 1, 2, 4, 5, 10 and 11 the first position has no low plane. Four T0 images have exactly one slot in the window, at that position (pieces `(1, 0)`, S1 rows 71, 82, 93 and 104, root rows 129, 385, 641 and 897 in block 1). A root whose only images feeding the block are among these four has $h=0$ and $D$ up to 1,024. Then every route of Theorem 1 pays nothing. Route A needs $C(0)-1=-1\ge2(\ell+130)$. Routes B, D and E get $32\cdot256-\Lambda(1,0)=0$ bits from each such piece. A prescribed row with $0<v_a\le465$ is therefore not certified by Theorem 1. The archive treats $h=0$ with the column-complement argument, which certifies at least three rows chosen by the root, not a prescribed row (**written proof**, layout from `pieces(1)`, **computational check**).
   Effect: no count changes. The archive's root-chosen rows still give 288 cells. On the one-unit family a height-0 root has at most four pieces and so at most four rows with $w_a>0$, which keeps at least six (**written proof**). The maximum of six failing rows in family.log is therefore still the maximum over the whole family.
   Repair: state Theorem 1 and the section 2 and 3 statements for $h\ge1$. Add that rows with $v_a=0$ are certified at every height, and cite the archive's $h=0$ argument for the root-chosen count.

2. **The average.py paragraph in section 3 gives a misleading account of "seven".** Location: "In the second case the search found no placement of the pieces, which are multiples of 256 scalars, that realises seven."
   Why it is misleading: average.py places pieces on only one root. That root is the one that is worst under all the old routes ($D=98816$, rate 58,100, paid $v=14103$), and the placement is a single greedy pass. For that root seven rows are impossible for a simpler reason. Each failing row must carry at least $\lceil14104/256\rceil\cdot256=14336$ scalars, and $7\cdot14336=100352>98816$ (**written proof**). The paragraph is about route B alone, and under route B alone seven is realised. After the same divisibility correction, 993 states $(K,D)$ of the dynamic programme in blocks 1, 2, 4, 5, 10 and 11 still give seven rows. I found an explicit placement for each of the first 200 that I tried. One example has $D=51968$ and 44 live rows, with seven setup rows of 6,656 scalars each against the route-B paid projection of 6,654. On that root the best of routes A, B and E pays 12,939, so the old routes together keep more than three rows there (**computational check**).
   Section 8 lists "the exact counts of sections 2, 3 and 7" as proved, and that includes this sentence.
   Repair: say that route B alone realises seven in those blocks. Say that average.py did not search for a seven-row root under all old routes, and give the divisibility argument for the one root it tried. The four-row conclusion for blocks 0 and 3 is unaffected, because it uses only the upper bound six.

3. **"Theorem 3 removes the tests for the response part" overclaims.** Location: section 6, last paragraph.
   Why: the hypotheses of Theorem 3 are root conditions, a route A to E for every cell with $\ell_t$ built from the union projection $P_t$. They can fail. The note itself says that $v_1$ can grow by the whole dimension of the other block. The theorem replaces the parity-complement test by a different sufficient root condition. It does not remove the need for one (**opinion**, based on the note's own budget paragraph).
   Repair: say that the response part of a column needs only the per-image route conditions of Theorem 3, which may fail for the first image in the order.

### Cosmetic

4. **The "uniform outside $B_a$" statements omit the passing restriction.** Theorem 1 says "Outside $B_a$, on every fiber of $z$, the masks and the early coins, the image is uniform if $s\ne0$". $B_a$ includes "the local L1 response passes". Off the passing set the archive extends the response by a fixed default, so a defaulted $s$ can lie on the list on a non-passing fiber that is outside $B_a$. The statement is then false there. The same applies to Theorem 3. Add "on the passing set". Nothing downstream uses non-passing fibers (**written proof**).

5. **On the one-unit roots, the reason given for route D dominating covers only B and E.** "At least as large as routes A, B and E, because a maximum is at least an average" proves the claim for B and E. Route A needs a separate inequality. A row with a piece of height $h$ has at least $256(24h-g(n))$ bits, and $256(24h-g(n))-1\ge\lfloor(256(24h-g(h))-1)/2\rfloor$ because $24h\ge2g(n)-g(h)$ when $g\le8$ (**written proof**; checked for all $1\le h\le n\le11$, **computational check**).
   Route C is not mentioned. It is also dominated. coverage.py requires both of route C's conditions, so route C pays at most the pair rate $\lfloor(2C(8)-1)/3\rfloor=31743$. Route C is used only at $h=10$, and any row with a piece of height at least 8 gives route D at least 47,103 (**written proof**).
   family.py does not assert `old_rate <= new_rate`. I found no cap where it fails (**computational check**).

6. **The section 3 description of the $h=11$ runs is inaccurate.** "Keep only three rows for $D\in[49466,78654]$, four rows from there to the largest $D$": rows.log has further three-row values at 78,656–78,659, 78,663–78,665 and 78,670.

7. **The value 32,308 holds for blocks 0 and 3 only.** Section 2 says "A root with a private S1 row that holds two complete images pays $v_a\le32{,}308$". In blocks 1, 2, 4, 5, 10 and 11, each of the four rows with two complete pieces has one piece with only ten readable slots. The richest row has 124,928 bits and pays 30,775 (family.log; **computational check**).

8. **"4,096 bits more than the direct bound" understates the gap.** The leftover-hash condition is $129\rho\ge4096+\ell'+260$. The direct condition is $129\rho\ge\ell+130$. The difference is $4096+130+(\ell'-\ell)$, which is at least 4,226. The conclusion "never better" holds a fortiori. The phrase "the source is a function of the key" is loose: given $z$ the key is constant and the source is a function of the masks. Without conditioning, both depend on $z$. The bound is void either way.

9. **The section 7 table mixes two quantities in its last row.** The "All" row puts 288 and 400, which are whole-block counts, in the column whose type entries sum to 104 and 160 (columns.log `sum` line). State both. The 104 is a sum of per-type worst cases, each against a root that concentrates its failures in that type, so no single root need attain it.

10. **"Holds on the one-unit roots with room to spare" overstates the margin.** The open inequality is written with $D+64t$. On the family the largest $(D+64t)/(v^*+1)$ is 6.61 against 7 in blocks 0 and 3, and 7.31 against 8 in the others (**computational check**). It does hold. The "six rows" in the same sentence is the shift-free count $D/(v+1)$, which is the right one for this family.

11. **The summary misdefines $v_a$.** Answers, item 1, says "$v_a$ is the dimension of the part of the block's observations supported on row $a$ alone". By section 1, $v_a=\max(w_a,2w'_a)$, which can be up to $2w_a$.

12. **Route C is not defined "with the root's own $\Lambda$ and $K$".** Section 2 claims this for routes A, B and C. The archive's common-factor sub-route uses $L-S$, a saving relative to the geometric loss over all potential pieces, and the note does not give its root-own form. Either define it or drop C from that sentence. Nothing numerical uses it.

13. **The symbol $t$ is overloaded in section 6.** In $\sum_t(D_{b_t}+64t_{b_t})$, $t$ is both the cell index and the count of pieces with $n<11$.

14. **Two items in the cited material that respcol's "Errors and gaps" does not mention.** Neither changes respcol.
    * [foldlaw/argument.md](../../foldlaw/argument.md#which-response-digits-are-available) justifies integer arithmetic with "$110\cdot31\cdot4<q/2$". S1 rows 0–59 hold radix-128 response digits in $[-64,63]$ (`digits(y,0,v,128,6,2048)` in moving/history.hpp). The correct product is about $60\cdot31\cdot64+50\cdot31\cdot4=125{,}240$, still far below $q/2$, so the conclusion holds and respcol's "no error in foldlaw" misses only a harmless misstatement (**written proof**).
    * [uncovered.md, section 4](../images/uncovered.md#4-digit-energy-on-a-coset) calls the small T2 entries "the stride-16 components of big entries". [frequency/argument.md](../../frequency/argument.md#setting) says "sixteen consecutive small entries", and prefix.hpp slices the setup into consecutive blocks (`slice(setup,j,256)`). respcol uses the consecutive convention, which I believe is the right one (**opinion**). Its conclusion $v_a=w_a$ on one-unit roots holds under either convention: for any coordinate subspace $S$, $\dim(S\cap P_\sigma)$ is the number of pairs $(c,c+64)$ inside $S$, which is at most $\dim S/2$ (**written proof**).

15. **maskonly.c accepts too wide a range.** It accepts response coefficients in $[-2048,2047]$, but three balanced radix-16 digits only represent $[-2184,1911]$. A value in $(1911,2047]$ would get a wrong top digit. In the run no sample was rejected, and with random digits a response coefficient has standard deviation about 137, so this never happened. It is immaterial.

## What I confirmed and how

### Item 1: Lemma 2 and route D

* **The masks are $\pm1$ only.** The L1-response masks have 31 coefficients, all $\pm1$. The model generator [denseb/masks.py](../../denseb/masks.py) uses `n=128, a=31, b=0` for level 1, the 110 rows used in `secondLevel` of history.hpp, through `mask(1,r)` with stride 16. The production ladder in `config.rs` has `(128, 31, 0, 129)`, and `D128_L2_OP_NORM_PM2_COUNT = 0`. [stream.rs](../../refs/stream.rs) admits `count_pm2 > 0` in general, but only the D64 shell uses it, with 31 entries $\pm1$ and 11 entries $\pm2$. Lemma 2 would survive $\pm2$ entries anyway: the residue at $Y\mapsto1$ modulo 2 is the number of odd coefficients, $31\equiv1$ (**written proof**). An aside outside respcol: the model's level-0 masks use `b=10`, while the production D64 shell has 11 entries $\pm2$. That level is not used here.
* **Lemma 2.** Modulo 2, $Y^{128}+1=(Y+1)^{128}$, so the ring is local with residue map $Y\mapsto1$, and $mu=1-2x$ lifts to an inverse modulo 8 through $(1-2x)(1+2x+4x^2)=1-8x^3$ (**written proof**, same as the note).
* **The low plane gives $Z_j$ modulo 16.** The low response plane is the balanced radix-16 digit `((x+8)&15)-8` (prefix.hpp, history.hpp), so on the passing set it gives $Z_j\bmod16$. Each plane is 16 whole chunks and blocks start at multiples of 1,024 chunks, so a readable position carries the complete low plane (**written proof**).
* **The integer computation is lane by lane.** Multiplication by $m(X^{16})$ in $R_{2048}$ acts on each stride-16 lane as multiplication by $m(Y)$ in $\mathbb Z[Y]/(Y^{128}+1)$. The integers stay below $q/2$ (see item 14 of the previous section), so the congruence modulo 8 holds lane by lane (**written proof**).
* **The readable entries are short.** T0-fed S1 entries are balanced base-8 digits, `((x+4)&7)-4`, in $[-4,3]$ (prefix.hpp line 18, history.hpp `digits(y,0,v,8,11,256)`). The eleventh digit lies in $[-2,2]$. A residue modulo 8 determines the entry (**written proof**).
* **What the conditioning fixes.** Given $z_{-r}$ and the masks, every other T0-fed row is fixed at the window positions, because each piece's observation contains all raw words of every native group its slots touch. Rows 0–64 and row 65 below column 128 are fixed by the root, the early coins and the points. The window avoids the suffix columns 128–194 of row 109, and columns 195–255 of row 109 are empty (`out0.resize(67*2048)`). The list depends on the root only and the masks are independent of the setup. Nothing else that the argument holds fixed depends on $z_r$ (**written proof**, layout from history.hpp and coverage.py).
* **The conditional law and the completion count.** $z$ is a linear image of a uniform tape, so it is uniform on a space of dimension $D$. Given $z_{-r}$, $z_r$ is uniform on a coset of dimension exactly $D-D_{-r}$. A readable pattern is compatible with at most $\prod2^{\Lambda(n,e)}$ tuples $z_r$ in the whole space, so at most that many in the coset. This holds when pieces of row $r$ repeat pieces elsewhere: the coset is then smaller and the bound is weak, but valid. Every block has $D\le190464$ (rows.log), and $(2^{32}/q)^{190464}<1.005$ (**written proof**).
* **The masses.** Route D has no row-test term because a single mask is always a unit. The rest of Theorem 1 inherits the archive's repeated-draw bound with $m\le45$ (**written proof** for the route D step; the rest is archive).

### Item 2: the list step

* **The list space.** $P_a=L\cap Z_a$ is the right space. On a fiber of $z$ and the masks the image is affine in the tape. Failure to be onto gives a nonzero functional whose pullback lies in $L$. It acts only on row $a$, so it lies in $Z_a$.
* **The bound $2^{\ell(v_a)}$.** `list_bits(v)` bounds $3\big(G(v,128,16)+2G(\lfloor v/2\rfloor,64,256)\big)$. Its two assertions, $8(g+63)\le4(v+127)$ and $\binom{g+62}{63}\le\binom{v+126}{127}$, together with $9<16$ give the $+4$. $G$ is increasing in its first argument. With $v_a=\max(w_a,2w'_a)$ and $w'_a$ an integer, $w_a\le v_a$ and $w'_a\le\lfloor v_a/2\rfloor$, so the list has at most $2^{\ell(v_a)}$ elements.
* **Inequalities (1).** The $L\cap Z_a$ are independent subspaces of $L$, and likewise the $L^+\cap Z_a$ in $L^+$. $S$ preserves row supports, so $S(P_a\cap P_\sigma)\subseteq L^+\cap Z_a$, and the archive's disjointness gives $2w'_a\le\dim(L^+\cap Z_a)$. Both inequalities in (1) hold (**written proof**, with the archive's 64-shift lemma and $\dim L^+\le D+64t$ taken as given).

### Item 3: one-unit roots

* **Each native group is two whole small entries.** A native group is 256 consecutive coefficients of $T_0[i]=U_{k_i}$, that is, two consecutive 128-word small entries under the convention of frequency/argument.md and prefix.hpp.
* **$w'_a=w_a/2$ exactly.** The pair subspace of either sign matches coefficient $c$ with $c+64$ inside one small entry. A coordinate subspace made of whole small entries meets it in exactly 64 dimensions per entry, so $w'_a=w_a/2$ and $v_a=w_a$, and $\sum_aw_a\le D$ needs no shift term. Under the other convention $w'_a\le w_a/2$ and $v_a=w_a$ still (cosmetic item 14).
* **Observations are coordinates and the pieces are independent.** Distinct columns make the observations coordinate functionals and the pieces independent. Each image has one piece per block, so $D$ is the sum of the piece dimensions (**written proof**).

### Item 4: the cap sweep, and the rerun scripts

* **Exactness of the sweep.** The per-row constraint "entropy at most $R$" separates over S1 rows, and $D$ is additive over them. So `capped(R)` attains $\max\{D(X):E(X)\le R\}$, where $E(X)$ is the largest row entropy. `largest` is monotone. For any piece set $X$ with $E(X)=R$, the count `D//(v+1)` is at most that of `capped(R)`, so the sweep maximum is the maximum over all $X$ with $h\ge1$. In both block types it is attained by the greedy placement on six setup rows, with 14 pieces per setup row (at most 64), so six is exact for $h\ge1$. Including $h=0$ (item 1 of the previous section) does not change it (**written proof**; placement check, **computational check**).
* **old_rate and new_rate.** `old_rate` is route A as $\lfloor(C(h)-1)/2\rfloor$, route E over the top $j$ rows with $j+1$ draws, which is optimal for independent pieces, and route B as $j$ draws when every live row is included. `new_rate` is route D, using $D-D_{-r}=D_{\{r\}}$ for independent pieces. Both implement the note's definitions.
* **The rerun.** I ran `python3 -B` on rows.py, family.py, average.py and columns.py, and compiled maskonly.c with `cc -O2` and ran it with 6,000 samples, all into a scratch folder. All five outputs are byte-identical to the stored logs (**computational check**).
* **The uncovered.md gap ends.** The 4- to 7-unit differences in respcol's errors item 3 are a run-granularity effect. coverage.py tests only the first $D$ of each run of constant $(D+\text{extra})/(k-1)$. The three quoted ends 3,463, 79,175 and 78,676 are exactly the ends of the runs that start at or contain 3,459, 79,168 and 78,670 (**computational check**).

### Item 5: Theorem 3

The exceptional event for cell $t$ is "$s_{b_t}\ne0$, on the root-fixed list built from $P_t$, and passing". Its unconditional probability is bounded by the block's own route. No step conditions on the other block's observations, so revealing them later cannot change the bound, and the union bound over $m\le2$ cells is legitimate. Outside the union, and on the passing set (item 4 of the previous section), the claim of uncovered.md gives joint uniformity on every fiber of the union.

The budget telescopes as stated. Rank-nullity for the projection of $L^+_\cup\cap Z_t$ to row $a_t$ has kernel $L^+_\cup\cap Z_{t+1}$, and $\dim L^+_\cup\le\sum_t\dim L^+_{b_t}$ (**written proof**).

### Item 6: section 5

* **The adjugate step.** $16$ is $\pi^{512}$ times a unit. $\delta^{\mathsf T}M\equiv0\pmod{\pi^{512}}$ gives $\det(M)\,\delta\equiv0$, so $v_\pi(\delta_r)\ge512-v_\pi(\det M)\ge128$, and $\delta\equiv0\pmod2$. That fixes the supports, which are uniform on $2^{98}$ per row.
* **The full-plane case.** With all three planes on the passing set, $Z$ is known exactly as an integer, and $\det M\ne0$ forces $\delta=0$, which gives $2^{-129\rho}$.
* **The bit-matrix step.** A $\rho\times n$ bit matrix has rank below $\rho$ with probability at most $(2^\rho-1)2^{-n}$. Entries modulo $\pi$ are digit-sum parities, which are uniform bits for uniform digits in $[-4,3]$.
* **The leftover-hash paragraph.** The collision computation is correct. Given $z$, the key $U_a$ is uniform on a coset of codimension exactly $\dim(L\cap Z_a)=w_a$. The source is a function of the masks, hence independent of the key. $\Pr[s-s'=d]\le\max_x\Pr[s=x]$, and $\tfrac12\sqrt{|R|\cdot\mathrm{CP}-1}$ gives the displayed distance. The only issue is the understatement in cosmetic item 8.

(**written proof** for all four.)

### Item 7: the numbers

Every number in the note that comes from a log matches it (**computational check**). These are:

* **Section 2 table:** all 33 entries.
* **Section 3:** the worst-row table; $(59392+5120)/7=9216$; route A 7,797; route B with loss 337,920 and 44 masks paying 8,480; the 29-image root with $D=59392$, 15,957 and three failing rows. Every one of the 44 S1 rows holds a complete piece, so that root exists in blocks 0 and 3.
* **The family table and text:** 16,640 and 16,896; 65,535 and 59,391 against $\ell(16640)+130=68275$; $\ell(32308)+130=131068\le131071<\ell(32309)+130$.
* **average.log** figures.
* **Section 4:** 1.56%; the limit .001492, which is in [directl3/README.md](../../directl3/README.md); 7,797 to 7,824; rises of 24 to 27; counts unchanged at exponent 24. On the slack: [columnlaw/README.md](../README.md#findings) gives actual charges of 1,336 to 1,396 ppm against a limit of 1,498. That is about 100 ppm, and against .001492 about 96 ppm. With 80 images, $640\cdot2^{-24}\approx38$ ppm fits.
* **Section 5:** the mask-only table; 14,190; 3,193 against route A's 3,355 at $h=5$.
* **The experiment table and ranges:** 4,808.8 to 4,827.2; 387.7 to 401.9; standard errors about 5.1 and 0.0046; 898 and 877 against 887.
* **Section 6:** 320, 160 and 32 columns; 128 columns.
* **Section 7:** the table.
* **Section 8:** 352.

The exceptions are those in cosmetic items 6, 7 and 10.

## Opinion: what the family's "four rows" measures

On the worst one-unit roots, the rows that "fail" fail the certificate, not the image. For these roots $P_a$ is spanned by whole small entries, a set $\Sigma_a$ of 130 of the 1,024. A failing pullback must satisfy $\lambda s_j=0$ for every $j\notin\Sigma_a$. Packed entries are short, so one CRT factor already identifies them, and this forces $s_j=0$ for all 894 such $j$ (**written proof** from the archive's short-entry property). So the bad event is that the response vanishes on 894 of 1,024 small entries. It is not "$s$ is one of $2^{68000}$ arbitrary patterns". Through Lemma 2, pinning those chunks of the low plane pins row $r$'s digits modulo 8 to an affine set of index 8 per pinned coefficient. That suggests a one-pattern bound with tens of thousands of bits to spare, which would certify every row on this family. I have not checked this (**opinion**). If it holds, the family is not evidence that four rows is a real limit. The list-plus-entropy method, which ignores the shape of $P_a$, is what stops at four.
