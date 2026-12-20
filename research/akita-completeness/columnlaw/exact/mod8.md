# The low-digit fourth moment with residues modulo 8

Goal: a bound on $\mathbb EX^4$ for the low pair that stays close to the truth below 8 active blocks, where the modulo-4 bound of [exact.md section 3](exact.md#3-the-low-digit-fourth-moment-with-residues-modulo-4) loses. It is run on the three fixed-input histories that fail only through this input: scatterEdge, single and right. Nothing in the protocol changes.

Labels as in [exact.md](exact.md): **Lean-verified**, **written argument**, **computational certificate** (integer or outward-rounded arithmetic that a script reproduces), **numerical experiment** (sampling, not a proof).

## Possible gaps in the sources, found while checking

1. **[exact.md](exact.md), result table and the failing-input table.** "With the ideal value the charge is 31 to 36 ppm" uses $3(420W_2)^2$, fourth root 778, as the low fourth moment of every pair. On these three histories the true moment is far larger on some pairs, so no valid bound can reach the *Ideal low digit* column there:
   * **60 pairs have an empty cell** (44 in single, 8 in scatterEdge, 8 in right): every coefficient of cell $r$ or of cell $r+512$ is 0. Its 128 rows then have $z=0$ and $f=-22$ on every proposal, so $X$ contains the constant $224\cdot(-22)=-4{,}928$. Sampled on six such pairs: fourth root of $\mathbb EX^4$ 4,971 to 4,981, mean $-4{,}923$ to $-4{,}935$ (section 6).
   * When the sparser cell has fewer than about 100 nonzero coefficients (of 3,840) the low digit is not close to uniform either. Single pair 72 (3 active blocks): fourth root 1,446, mean $-735$; right pair 125: 1,805, mean $-1{,}309$ (sections 5 and 6).

   The value 734–744 sampled in exact.md section 3 does not describe these pairs. [exact.md](exact.md) now says so and gives the recomputed charge: 210, 524 and 651 ppm for scatterEdge, single and right with the bounds of this note.
2. **The deduction of the design.** Subtracting $0.765a$ in the exponent, as in the modulo-4 bound with the largest loss set to 1, is valid but costs a factor up to $e^{0.765a}$. Section 2 proves a smaller charge and the program uses the smaller of the two.
3. No error was found in [powers/argument.md](../../powers/argument.md) equation (1), in `maclaurin`, `productExp` or `retainedLoss`, or in the orbit representatives of [parity.cpp](../../powers/parity.cpp) as used here.

## Result

The modulo-8 bound was run on the 1,527 pairs of scatterEdge, single and right whose modulo-4 fourth root exceeds 800. It is valid on every pair (computational certificate resting on the written arguments of sections 1 and 2), and every check of section 5 passes.

* **Where the pair has no sparse cell it is tight.** On the 848 pairs whose sparser cell has at least 150 nonzero coefficients (3 to 11 active blocks), the fourth root is 778 to 808, median 778. The ideal is 778. The modulo-4 bound gave 805 to 3,068, median 2,361, on the same pairs.
* **By active blocks** the median fourth root is 1,718, 1,211, 783 and 779 at 2, 3, 4 and 5 blocks, and 778 from 6 blocks on. The modulo-4 medians were 4,108, 4,069, 2,731 and 2,512.
* **It is not tight on 651 pairs, at 2 to 6 active blocks.** All but 6 of them have a cell with fewer than 150 nonzero coefficients; 60 have an empty cell. On those with fewer than 100 the true moment is itself above 778 (sampled fourth root 873 to 4,981), so no bound can reach 778 there. Against the sampled truth the bound is 1.1 to 1.45 times $\mathbb EX^4$ with at least 150 nonzero coefficients in each cell, 2 to 3.6 times with 50 to 149, and far above it (13 to 2,000 times) with an empty cell or 3 to 8 nonzero coefficients (section 7).

A caller may take, per pair, the smaller of this bound and the modulo-4 bound. That only matters on the 60 pairs with an empty cell, where the modulo-4 bound is smaller (7,743 against 9,524).

* **Pairs with an all-zero cell (section 8).** On those 60 pairs a one-cell run gives fourth root 5,479 for $\mathbb EX^4$, against a sampled 4,974.

## 1. The expansion (written argument)

**Setting.** Rows $i=2t+l$ with $t\in[0,128)$ and cell $l\in\{0,1\}$ (cells $r$ and $r+512$ of pair $r$). Weight $w_i=1$ if $4\mid t$, else 2; $W=448$, $W_2=832$, and $W_m=\sum_iw_i^m$ is 448, 832, 1,600, 3,136. Sites $(b,s)$, block $b<30$, shift $s<128$. The coefficient of row $i$ at site $(b,s)$ is $a_{i,bs}=c_{b,l}[(t-s)\bmod128]$, negated when $t<s$ (the negacyclic rotation). Block $b$ draws a support $S_b$ of 31 shifts from the colex law and 31 fair signs. The response is $z_i=\sum_b\sum_{s\in S_b}\varepsilon_{bs}a_{i,bs}$, with balanced low digit $x_i=((z_i+8)\bmod16)-8$, parity $p_i$, $f(z)=x^2-22+p$ and $X=\sum_iw_if(z_i)$.

**Characters.** On the 8 residues modulo 16 of parity $p$, $f=\sum_{\kappa=1}^7\hat c_\kappa(p)\,e(\kappa z/16)$ with $e(u)=e^{2\pi\mathrm iu}$ and $\hat c_0=0$. Since $f$ is real and $e((8-\kappa)z/16)=(-1)^p\,\overline{e(\kappa z/16)}$ on the grid, $|\hat c_{8-\kappa}(p)|=|\hat c_\kappa(p)|$. [lowfourth8.py](lowfourth8.py) asserts this.

Fix the supports. Then every parity $p_i$ is fixed and only the signs vary. Expand $X^4$ over four slots (row, $\kappa$). For one slot tuple let $A_i$ be the sum of the frequencies on row $i$. Averaging over the signs gives
$$
 \mathbb E_\varepsilon\prod_{\rm slots}e(\kappa z/16)=\prod_{(b,s):\,s\in S_b}\cos(\pi v_{bs}/8),\qquad v_{bs}=\sum_iA_ia_{i,bs}.
$$
$|\cos(\pi v/8)|$ depends only on $v\bmod8$, and $v\bmod8$ depends only on the labels $A_i\bmod8$. Group them as 0, $\pm1$, $\pm3$, $\pm2$, 4.

**All labels 0.** Then $e(A_iz_i/16)=(-1)^{(A_i/8)p_i}$ is constant on the grids. For independent uniform draws on the same grids every tuple with a nonzero label averages to 0. So these tuples sum exactly to that independent fourth moment, at most $3(420W_2)^2$ (finite enumeration of [powers](../../powers/argument.md#fourth-moment-for-the-low-pair); scalar step **Lean-verified** `uniformFourth`).

**Other tuples.** With $\lambda(v)=0,\ .076,\ .292,\ .617,\ 1$ for $v\equiv0,\ \pm1,\ \pm2,\ \pm3,\ 4\pmod8$,
$$
 |\cos(\pi v/8)|\le1-\lambda(v):\quad 1-\cos\tfrac\pi8=.07612,\ \ 1-\cos\tfrac\pi4=.29289,\ \ 1-\cos\tfrac{3\pi}8=.61732,\ \ \cos\tfrac\pi2=0 .
$$
The product $F_S=\prod_{s\in S}(1-\lambda(v_s))\in[0,1]$ depends on the tuple only through its *pattern*: the distinct rows with a nonzero label and their exact labels modulo 8. Rows of label 0 do not enter $v$. At the fixed supports, pull $F_S$ out of each pattern's sum and bound the rest:

* A row holding $m$ slots with label $c$ contributes $\sum\prod_j|\hat c_{\kappa_j}(p_i)|$ over $\kappa\in\{1..7\}^m$ with $\sum\kappa_j\in c$. This is at most $\mu_m(c)$, the larger over the two grids. By $\kappa\mapsto8-\kappa$ the two signs of a label $\pm c$ carry equal mass on each grid, each at most $\mu_m(\pm c)/2$. $\mu_m(\pm1)$ and $\mu_m(\pm3)$ differ, so the labels are kept apart.
* Its weight is $w_i^m\le2^{m-1}w_i$.
* Rows of label 0 are summed over all 256 rows: $W_m\mu_m(0)$. This also counts rows that coincide with other rows of the tuple. All these terms are nonnegative, so the overcount is allowed.

$F_S$ no longer depends on the coefficients, so only now average over the supports. This is the order of the archive: the parity grids depend on the supports. Summing over the 15 set partitions of the four slots and all label assignments,
$$
 \mathbb EX^4\le3(420W_2)^2+\sum_{\text{partitions, labels}\ne0}\ \prod_{\text{label }0}W_m\mu_m(0)\prod_{\text{label }c\ne0}2^{m-1}\mu_m(c)\cdot R(n_1,n_3,n_2,n_4),
$$
where $n_c$ counts the rows of label $c$ and
$$
 R(n_1,n_3,n_2,n_4)=\sum_{\substack{\text{ordered tuples of }d\text{ distinct rows,}\\ \text{first }n_1\text{ labelled }\pm1,\text{ then }\pm3,\ \pm2,\ 4}}\ \prod_jw_{i_j}\cdot2^{-(n_1+n_3+n_2)}\sum_{\text{signs}}\mathbb E_SF_S .
$$
[lowfourth8.py](lowfourth8.py) evaluates this sum (`error`) from the 69 values of $R$, $d=n_1+n_3+n_2+n_4=1..4$.

## 2. The support average (written argument)

**Equation (1).** For one block and $0\le f_j\le1$, $\mathbb E_B\prod_{j\in B}f_j\le e^{-.245t-.190v}$ with $t=\sum_{j<121}(1-f_j)$, $v=\sum_{121\le j<126}(1-f_j)$ ([powers](../../powers/argument.md#two-facts-about-the-colex-law); `maclaurin` and `productExp` of [Layers.lean](../../residue/Layers.lean) assume only $f\ge0$, so a factor 0 is allowed; the vertex check is `constants.py`). Blocks are independent. With $f=1-\lambda$, per block
$$
 .245t+.190v=.245\Lambda_b-D_b,\qquad D_b=.055\sum_{j=121}^{125}\lambda_j+.245\,(\lambda_{126}+\lambda_{127})\in[0,.765],
$$
$\Lambda_b=\sum_j\lambda_j$. So $\mathbb E_SF_S\le e^{-.245\Lambda+D}$ with $\Lambda=\sum_b\Lambda_b$ and $D=\sum_bD_b\le.765a$. Here $a$ counts the blocks with a coefficient not divisible by 8 in either cell; in the others every $v\equiv0$.

**Plain bound.** $\mathbb E_SF_S\le\exp(-(.245\Lambda-.765a)_+)$. The scalar step is **Lean-verified** `retainedLoss` (with each $\lambda\le1$, at most $5a$ in shifts 121–125 and $2a$ in 126–127). This is the bound of the design.

**Translations.** $a_{t+1,s+1}=a_{t,s}$, and a row or a site that wraps past 127 changes sign. Translating all rows of a pattern by $\tau$ therefore moves each site $s$ to $s+\tau$ and multiplies whole rows and whole sites by $\pm1$. Since $\lambda$ is even, the losses of the translated pattern with labels $L$ are those of the original pattern with labels $\sigma(\tau)L$ (some rows negated), moved by $\tau$. Summed over all signs of the labels, the charge of a translation orbit is
$$
 \sum_{\sigma}\sum_{\tau<128}w(\tau)\,\mathbb E_SF_S(P+\tau,\sigma L)\le\sum_{\sigma}e^{-.245\Lambda(\sigma L)}\sum_{\tau<128}w(\tau)e^{D_\tau(\sigma L)},
$$
where $w(\tau)$ is the product of the weights of the translated rows and $D_\tau$ is the deduction of the profile moved by $\tau$. $\Lambda$ and the counts per class do not depend on $\tau$; $D_\tau$ does.

**Averaging the deduction over the orbit (new).** Write $D_\tau=\sum_{b}\sum_{k=0}^{6}c_k\lambda_{b,\,121+k-\tau}$ with $c=(.055,.055,.055,.055,.055,.245,.245)$, $\sum_kc_k=.765$, $b$ over the $a$ blocks. The weights $c_k/(.765a)$ sum to 1 over the $7a$ pairs $(b,k)$. By convexity of $\exp$,
$$
 e^{D_\tau}\le\sum_{b,k}\frac{c_k}{.765a}\,e^{.765a\,\lambda_{b,121+k-\tau}} .
$$
As $\tau$ runs over $[0,128)$, $121+k-\tau$ runs once over every shift of block $b$. Summing over $\tau$, with $w(\tau)\le M=\max_\tau w(\tau)$ and $W_t=\sum_\tau w(\tau)$,
$$
 \sum_\tau w(\tau)e^{D_\tau}\le W_t+M\sum_\tau(e^{D_\tau}-1)\le W_t+\frac Ma\sum_ch_c\big(e^{.765a\lambda_c}-1\big),
$$
with $h_c$ the number of sites of class $c$. Since $e^{x\lambda}-1\le\lambda(e^x-1)$ on $[0,1]$, this is never worse than the chord bound $W_t+M(e^{.765a}-1)\Lambda/a$. The program charges each orbit and sign pattern
$$
 \min\Big(W_te^{-(.245\Lambda-.765a)_+},\ \ e^{-.245\Lambda}\big(W_t+\tfrac Ma\textstyle\sum_ch_c(e^{.765a\lambda_c}-1)\big)\Big).
$$
In the direct check of section 5 the one-row and two-row charges are 1.01 to 1.97 times the exact value of equation (1) at the real site positions on pairs with 2 or 3 active blocks, and 1.23 to 4.49 at 4 and 5 blocks (sums above $10^{-4}$). The remaining loss is that the $a$ blocks share one translation, so the convexity step allows all of a pattern's losses to line up at shifts 121–127. Using the column sums $\sum_b\lambda_{bs}$ would avoid it, but I estimate it costs more than the rest of the enumeration together. This loss is a small part of the gap to the truth in section 6. With no deduction at all (not a valid bound; `bound` returning $W_t\cdot$`upper`$[\lfloor245\Lambda/1000\rfloor]$), single pair 72 gives 1,727 and single pair 34 gives 830, against 1,835 and 928 (numerical experiment).

**Labels modulo units (written argument).** Multiplying every label by $-1$ negates every $v$ and keeps every $\lambda$. Multiplying by 3 maps $v$ to $3v$: classes $\pm1$ and $\pm3$ swap, $\pm2$ and 4 stay. The same holds for the row labels. So the orbit $\{L,-L,3L,-3L\}$ has four elements when some label is odd, and the charge of $3L$ is that of $L$ with $h_1$ and $h_3$ swapped. When all labels are even the orbit is $\{L,-L\}$, or $\{L\}$ when all are 4. The program visits one tuple per orbit: the first odd label is 1; otherwise the first label other than 4 is 2. It charges $2B(L)$ and $2B(3L)$, or $2B(L)$, or $B(L)$.

**Representatives (written argument, the archive's).** Subsets of rows are visited by the representatives of [parity.cpp](../../powers/parity.cpp): the start of a smallest circular gap is moved to index 0 or 1. Every subset is reached at least once. Equal smallest gaps and stabilisers overcount, which only increases a sum of nonnegative terms. One overcount is removed exactly: the pair $\{i,i+128\}$ is its own image under the translation by 64, so each such pair and label assignment is counted twice; its weight sum is halved.

## 3. The computation (computational certificate)

[lowmod8.cpp](lowmod8.cpp) computes the 69 sums per pair in integers:

* Per row and label $L=1..7$ it stores three bit planes of $(La)\bmod8$ over the $128a$ sites of the active blocks, built from the integer coefficients.
* The sum over the rows of a subset is incremental over the nested loops of the representatives, as in lowmod4.cpp: a ripple-carry addition modulo 8 on the planes, $s_0=p_0\oplus q_0$, $s_1=p_1\oplus q_1\oplus(p_0q_0)$, $s_2=p_2\oplus q_2\oplus\mathrm{maj}(p_1,q_1,p_0q_0)$. The class counts are popcounts of $s_0$ (odd), $s_0(s_1\oplus s_2)$ ($\pm3$, since $3=011$, $5=101$, $1=001$, $7=111$), $\bar s_0s_1$ ($\pm2$) and $\bar s_0\bar s_1s_2$ (4).
* $e^{-x/1000}$ is the archive's table `upper[k]`$\ \ge10^{12}e^{-k/1000}$: $v_{k+1}=\lceil1000v_k/1001\rceil$ and $(1000/1001)^k\ge e^{-k/1000}$. The index is $\lfloor245\Lambda/1000\rfloor$ with $\Lambda$ in thousandths, so it never exceeds the true exponent. Indices above 70,000 use the floor value $10^{-12}$.
* $J_a(c)\ge2^{32}(e^{.765a\lambda_c}-1)/a$ is computed in long double with margin $10^{-9}$ and checked against exact rational bounds (section 5). Products are 128-bit; each charge and each final sum is rounded up.
* [lowfourth8.py](lowfourth8.py) computes the masses $\mu_m(c)$ from the grid coefficients and the partition sum in floating point with the archive's margin $1+10^{-9}$.

| $m$ | $\mu_m(0)$ | $\mu_m(\pm1)$ | $\mu_m(\pm3)$ | $\mu_m(\pm2)$ | $\mu_m(4)$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 27.314 | 4.686 | 8 | 2 |
| 2 | 420 | 274.745 | 365.255 | 544 | 160 |
| 3 | 7,104 | 24,216.074 | 18,151.926 | 15,968 | 8,648 |
| 4 | 454,416 | 695,827.487 | 742,892.514 | 835,840.001 | 382,720 |

The output, one line per pair, is in [mod8/](mod8): pair, $a$, and the 69 sums scaled by $10^{12}$ in the order of `keys` in lowmod8.cpp. `low_fourth_mod8(line, par_row)` in [lowfourth8.py](lowfourth8.py) turns a line into the bound. Run time on one core of the M5 Ultra: 8 to 14 s per pair at 2 to 11 active blocks; the 1,527 pairs took 32 minutes on 10 processes, on a machine shared with other work.

## 4. Pairs computed

Every pair of scatterEdge, single and right whose modulo-4 fourth root exceeds 800: 512, 512 and 503 pairs, 1,527 in all. The other 9 pairs of right (10 or 11 active blocks) keep the modulo-4 value. Both bounds are valid, so a caller may take the smaller per pair; the choice uses only the history and the pair.

## 5. Validation

From [lowmod8_check.py](lowmod8_check.py), log in [lowmod8_check.log](lowmod8_check.log).

1. **Constants (computational certificate).** Every $J_a(c)$, $a=1..30$, is at least $2^{32}(e^{.765a\lambda_c}-1)/a$ by an exact rational upper bound of the exponential; the largest ratio is $1+8\cdot10^{-9}$. `upper[k]`$\cdot e^{k/1000}\ge10^{12}$ by an exact lower bound at every 100th index.
2. **Coverage (computational certificate).** With every attenuation 1 the charged mass is $1.255349\cdot10^{17}$, above the total mass $(W\sum|\hat c|)^4=1.253456\cdot10^{17}$. No label class is missed. lowfourth8.py asserts this.
3. **Enumeration.** `lowmod8 --unit` on single pair 72 gives every sum at least $d!\,e_d(w)$, the exact ordered count. The overcount of the representatives is 1.0000 to 1.0177.
4. **One-row and two-row sums against a direct computation.** For 10 pairs with 2, 3, 4, 7 (single), 2, 5, 9 (scatterEdge) and 3, 5, 11 (right) active blocks, all 14 sums with $d\le2$ are recomputed from the signed rows over all ordered tuples and all $7^d$ labels, with equation (1) at the tuple's own site positions: no translations, no representatives, no bit planes, no label orbits. lowmod8 is never below it. The ratio is 1.014–1.97 on the pairs with 2 or 3 active blocks. At 4 and 5 blocks it is 1.23–4.49 for the sums above $10^{-4}$ and up to 34 for the smaller ones. At 7 to 11 blocks it rises to $2\cdot10^5$: the direct values are below $3\cdot10^{-7}$ and lowmod8 sits near the table floor ($10^{-12}$ per unit of weight). There all sums with $d\le2$ together move the bound by less than $1.3\cdot10^{-7}$ of the main term.
5. **Three-row and four-row subsets.** 240 random subsets of 3 or 4 rows (any rows, not representatives) on single pairs 72 and 26, scatterEdge 34 and right 100, run through the same extension code with a debug entry point (`--subset`). For all 90,432 label tuples the program visits, the counts of sites per class equal a direct count from the signed rows. The counts of $3L$ equal the swap. The per-key sums equal a plain sum over all $7^d$ label tuples, with no orbit reduction, to the last integer.
6. **Truth (numerical experiment).** 20,000 proposals from the real law (31 shifts by `colex.unrank` per block, 31 fair signs; the fast unrank used for speed equals `colex.unrank` on 302 ranks including 0 and $2^{98}-1$):

| Pair | Active blocks | Sampled $\mathbb EX^4$, fourth root | Mean of $X$ | Modulo-8 bound, fourth root | Bound / sampled $\mathbb EX^4$ | Modulo-4 bound, fourth root |
|---|---:|---:|---:|---:|---:|---:|
| single 72 | 3 | 1,446 | −735 | 1,835 | 2.60 (107 s.e. above) | 4,130 |
| right 112 | 3 | 1,537 | −870 | 1,959 | 2.64 (123 s.e. above) | 4,237 |
| scatterEdge 80 | 4 | 738 | 2 | 778 | 1.23 (11 s.e. above) | 2,270 |
| right 100 | 5 | 744 | −2 | 778 | 1.20 (8 s.e. above) | 2,412 |

## 6. How tight

Fourth root of the bound. The ideal is 778. First, all 1,536 pairs of the three histories by active blocks (blocks with a coefficient not divisible by 8); pairs with an empty cell are taken out into the last row. *Computed* counts the pairs run through lowmod8; the 9 others keep the modulo-4 value. *Better of the two* is the smaller bound per pair.

| Active blocks | Pairs | Computed | Modulo-8 min | median | max | Modulo-4 min | median | max | Better of the two, median | max |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 40 | 40 | 929 | 1718 | 1949 | 3969 | 4108 | 4589 | 1718 | 1949 |
| 3 | 268 | 268 | 778 | 1211 | 7477 | 2609 | 4069 | 7761 | 1211 | 7477 |
| 4 | 474 | 474 | 778 | 783 | 7182 | 1265 | 2731 | 7773 | 783 | 7182 |
| 5 | 293 | 293 | 778 | 779 | 1117 | 1109 | 2512 | 4404 | 779 | 1117 |
| 6 | 149 | 149 | 778 | 778 | 977 | 1297 | 2514 | 4645 | 778 | 977 |
| 7 | 109 | 109 | 778 | 778 | 778 | 1181 | 2159 | 2663 | 778 | 778 |
| 8 | 60 | 60 | 778 | 778 | 778 | 847 | 1375 | 2803 | 778 | 778 |
| 9 | 60 | 60 | 778 | 778 | 778 | 818 | 913 | 2324 | 778 | 778 |
| 10–11 | 23 | 14 | 778 | 778 | 778 | 782 | 815 | 1265 | 778 | 798 |
| one cell empty | 60 | 60 | 9524 | 9524 | 9524 | 7737 | 7743 | 7762 | 7743 | 7762 |

The same pairs (without the empty cells) by the number of nonzero coefficients in the sparser cell of the pair, out of 3,840. This, not the block count, decides whether the bound is tight.

| Nonzero coefficients in the sparser cell | Pairs computed | Modulo-8 min | median | max | Above 800 |
|---|---:|---:|---:|---:|---:|
| 1–9 | 36 | 4568 | 5672 | 7477 | 36 |
| 10–49 | 0 | – | – | – | 0 |
| 50–99 | 270 | 893 | 1746 | 2280 | 270 |
| 100–149 | 313 | 781 | 896 | 1184 | 279 |
| 150–3840 | 848 | 778 | 778 | 808 | 6 |

**Against the truth (numerical experiment).** Per history and group, the pair with the largest bound and the pair at the median, 4,000 proposals each ([lowmod8_check.log](lowmod8_check.log), survey lines):

| Sparser cell | Pairs (history, pair, active blocks) | Bound, fourth root | Sampled, fourth root | Sampled mean of $X$ |
|---|---|---:|---:|---:|
| empty | 6 pairs, 3–4 blocks | 9,524 | 4,971–4,981 | $-4{,}935$ to $-4{,}923$ |
| 3–8 nonzero | scatterEdge 171 (3), 163 (3); right 365 (3), 412 (4) | 5,676; 5,064; 7,477; 5,853 | 1,223; 922; 1,680; 873 | $-887$; $-409$; $-1{,}494$; $-245$ |
| 50–99 | single 65 (4), 161 (3); scatterEdge 125 (4), 268 (3); right 125 (4), 223 (2) | 2,082; 1,709; 2,036; 1,604; 2,280; 1,798 | 1,596; 1,344; 1,574; 1,275; 1,805; 1,412 | $-1{,}117$ to $-573$ |
| 100–149 | single 262 (4), 428 (4); scatterEdge 33 (6), 255 (4); right 107 (5), 42 (4) | 1,184; 896; 977; 896; 1,016; 896 | 866; 727; 751; 744; 739; 747 | $-221$ to 8 |
| 150 or more | single 158 (4), 284 (3); scatterEdge 107 (5), 281 (4); right 110 (5), 196 (5) | 803; 778; 779; 778; 808; 778 | 746; 738; 720; 760; 738; 728 | $-53$ to 8 |

The sampling error of $\mathbb EX^4$ is 1 to 8% (under 2% in the fourth root).

## 7. Where it is still not tight, and why

The bound is above 800 on 651 of the 1,527 pairs. The block count is not the cause: the sparser cell is. In order of size:

* **An empty cell (60 pairs).** Its rows have $z=0$ always, so $X=-4{,}928+Y$ with $Y$ the other cell's part. The truth is about $4{,}975^4$. The bound charges each such row the full coefficient mass $\sum_\kappa|\hat c_\kappa|=42$ at attenuation 1, where the true value is $|f(0)|=22$: the characters at $z=0$ cancel in $\hat c$, and the absolute values lose that. Hence 9,524, about $224\cdot42$. The modulo-4 bound is smaller here (7,743), and a caller should take it. A bound close to the truth would split off the constant, $\|X\|_4\le4{,}928+\|Y\|_4$, and bound $\mathbb EY^4$ over the 128 rows of the other cell. Section 8 does this.
* **3 to 8 nonzero coefficients in a cell (36 pairs, 33 of them in right).** The same effect, slightly weakened: each row of that cell has a handful of nonzero entries, $z$ is 0 on most proposals, and the bound is 5,064 to 7,477 against a truth of 873 to 1,680. Splitting off the expected value of these rows would be the analogue of the fix above. **Not done.**
* **50 to 149 nonzero coefficients (583 pairs, median bound 1,746 and 896).** Here the truth is itself above 778 when the cell has fewer than about 100: a row's response is a sum of few signed $\pm1$ or $\pm2$ terms, $z\bmod16$ is far from uniform and $X$ has a mean of several hundred. The bound is 1.2 to 1.38 times the truth in fourth root. The excess has three sources, all from section 1: the absolute value of each tuple's sign average (the largest terms are four distinct rows labelled $\pm1$, the $(\mathbb EX)^4$-like part, which are positive and lose little), the mass of the larger parity grid with $w^m\le2^{m-1}w$ and free sums over label-0 rows, and the deduction of section 2 (with no deduction at all single pair 72 would give 1,727 instead of 1,835).
* **150 or more (6 pairs above 800, at most 808).** Tight: 1.02 to 1.10 times the sampled truth in fourth root.

The pairs above 800 have 2 (40 pairs), 3 (257), 4 (231), 5 (81) and 6 (42) active blocks. Few active blocks and a sparse cell go together in these histories: at 2 active blocks the sparser cell has 64 to 116 nonzero coefficients on every pair, which is why no pair there reaches 778.

## 8. Pairs with an all-zero cell

On 60 pairs (44 of single, 8 of scatterEdge, 8 of right) every coefficient of cell $r+512$ is exactly 0, in all 30 blocks. The other cell is not all zero.

**Split (written argument).** The 128 rows of the zero cell have $z_i=0$ on every proposal, so $f(z_i)=-22$ and their part of $X$ is $-22\cdot224=-4{,}928$. Hence $X=-4{,}928+Y$ with $Y=\sum_{i\in\text{cell }r}w_if(z_i)$, and by the triangle inequality $\|X\|_4\le4{,}928+\|Y\|_4$.

**The bound on $\mathbb EY^4$ (written argument).** Sections 1 and 2 apply to the rows of one cell without change. The expansion runs over four slots on those 128 rows; label-0 rows are summed over the cell, with $W_m$ halved to 224, 416, 800, 1,568; a translation keeps the cell, so the orbit sums and the averaging of the deduction are the same statements on fewer rows. The all-zero labels give the fourth moment of $\sum w_if_i$ for independent $f_i$, each uniform on its grid. These have mean 0, variance 420 (even grid) or 336 (odd grid) and fourth moment 454,416 or 198,912, so the fourth cumulants $454{,}416-3\cdot420^2$ and $198{,}912-3\cdot336^2$ are negative and
$$
 \mathbb E\Big(\sum_iw_if_i\Big)^4=3\Big(\sum_iw_i^2\sigma_i^2\Big)^2+\sum_iw_i^4\kappa_{4,i}\le3(420\cdot416)^2 ,
$$
fourth root 550.

**Representatives (written argument).** Rows of cell $l$ have row index $2t+l$, of one parity, and a translation moves the index by an even amount. The representatives of a subset of cell $l$ are therefore those of [parity.cpp](../../powers/parity.cpp) with first row $l$ and even gaps: `lowmod8 --cell l` runs the same loops over even gaps only.

**Computational certificate.** [mod8/](mod8) `NAME.cell` holds the 69 one-cell sums of the 60 pairs. `low_fourth_zero_cell` in [lowfourth8.py](lowfourth8.py) returns $(4{,}928+\lceil\|Y\|_4\rceil)^4$. [charge.py](charge.py) checks in `NAME.source` that cell $r+512$ is all zero before it uses the value. On all 60 pairs the bound on $\|Y\|_4$ is 550 and on $\|X\|_4$ 5,479.

**Checks ([lowmod8_cell_check.log](lowmod8_cell_check.log)).**

* Coverage: with every attenuation 1 the one-cell charge is $7.8586\cdot10^{15}$, above the total mass $(224\sum|\hat c|)^4=7.8341\cdot10^{15}$.
* `--cell-unit`: every sum is at least $d!\,e_d(w)$ over the 128 rows; overcount 1.0000 to 1.0362.
* The 14 one-row and two-row sums against a direct computation with equation (1) at the real site positions, on 4 pairs: never below, ratio from 1.31.
* Every stored line is reproduced, and its cell $r+512$ is all zero.
* Truth, 20,000 proposals on 4 pairs (**numerical experiment**): sampled fourth root of $\mathbb EY^4$ 521 to 524, bound 550, 9 to 10 standard errors above. Sampled fourth root of $\mathbb EX^4$ 4,972 to 4,975, bound 5,479.

**What is lost.** The triangle inequality costs 5,479 against 4,975. Moving the constant into the centre of the charge would use the centred value, about 525. That changes [charge.py](charge.py) more deeply and is not done; the three histories pass without it. The 36 pairs with 3 to 8 nonzero coefficients in a cell are not covered by this section.

## Reproduction

`STAGED` is the scratchpad holding `stage13/`. `PY` is a Python with numpy.

```sh
c++ -O3 -march=native -std=c++17 -o lowmod8 lowmod8.cpp
lowmod8 STAGED/stage13/single.source 0 1 2 ... > mod8/single.mod8       # pairs of section 4, 8 to 14 s each
PY -B lowfourth8.py                                                      # masses and the coverage check
PY -B lowmod8_check.py ./lowmod8 STAGED/stage13 > lowmod8_check.log      # about 4 minutes; the survey about 2 minutes
PY -B lowmod8_check.py ./lowmod8 STAGED/stage13 --survey >> lowmod8_check.log
PY -B lowfourth8.py --table STAGED/stage13 scatterEdge single right
lowmod8 STAGED/stage13/single.source --cell 0 66 67 74 ... > mod8/single.cell   # the pairs whose cell r + 512 is all zero
PY -B lowmod8_cell_check.py ./lowmod8 STAGED/stage13 > lowmod8_cell_check.log
```
