# What randomness is left for blocks 14, 15, 29 and 6–9 when T0 fixes the setup

For sections 5.3–5.4 and the addendum, use the [corrections for full groups](../eqweights/eqweights.md#errors-and-gaps-found). The single-phase criterion in this draft fails when the word phases align.

Private research note, 19 December 2026. Scope: the [direct 30-variable fp32 schedule](../../refs/schedule-catalog.tsv#L94) at 73,231 bytes, the ideal shared setup, one raw proposal per early level, and an honest root and query fixed before setup. Nothing here changes the sampler, the setup reuse, the challenge law, the retry budgets, the admission conditions or the proof format.

Labels: **Proof** means a written proof in this note. **Archive** means a written or Lean-checked result elsewhere in the archive, cited where used. **Code** means read off the pinned reference model. **Toy check** means exhaustive enumeration at small parameters. **Experiment** means a sampling measurement on real cells. **Estimate** means a calculation that assumes independence that is not proved. **Conjecture** and **open** mean what they say. Nothing in this note is Lean-verified.

## Errors and gaps found

1. **[uncovered.md](../images/uncovered.md#52-block-14) overstates the obstruction for block 14.** It says the source needs all 710 T0 images and that no list or entropy argument works once T0 fixes every setup row. That is true if one fixes the S1 rows. The source of block 14 depends on those rows only through the partial opening $E_1$ at the L1 point, which is 16,384 field words. The S1 rows hold about 96 times more information than that. An argument that reveals $E_1$ and not S1 leaves almost all of the setup free ([section 5](#5-averaging-over-the-setup-a-hash-in-digit-coordinates)). No proof in that note is wrong.
2. **The route proposed for this note fails at its second layer.** With the setup fixed, the moments of the *source digits* match the uniform ones ([Theorem A](#3-the-source-digits-over-the-point-setup-fixed)). The moments of the *cell* do not follow, for two independent reasons: the point holds 1,536 bits and one image holds 4,096, and the Fourier norm that the character bound must pay grows by a factor of at least $2^{3.4}$ per source word over 16,384 words ([section 4](#4-the-second-layer-setup-fixed)).
3. **Two different points share one name.** The "shared opening point" of [marginal.md](../../directl3/marginal.md) is the L2 point (ten coordinates, used for $E_2$). The point that enters blocks 14, 15 and 29 is the L1 point (twelve coordinates used). They are independent draws.
4. **The archived [history.hpp](../../moving/history.hpp#L111) uses radix 128 for the root response digits.** The staged model uses radix 8, as [model.py](../../reference/model.py) says it should. The experiment here uses the staged model.

## Answers in brief

1. **Dependency map** ([section 1](#1-what-each-source-depends-on)). In the ideal model the L1 point and the L1 masks are independent of the setup. Block 14 depends on the setup only through the base-8 digits of T0 images, and on the point. Blocks 6–9 depend on the setup through the same digits and through the nonlinear suffix, and on the L1 masks; they do not depend on the point. Block 15 mixes both. Block 29 is nonlinear in everything.
2. **The point alone is too little.** With the setup fixed, the point has 1,536 bits and the L1 masks have 14,190. One image has 4,096 bits and a column has four or five cells. A law for a cell at a fixed setup is a statement about one fixed function of the point. No method here proves it ([section 4](#4-the-second-layer-setup-fixed)). In an experiment on real cells with the identity root, where T0 equals the setup, block 14 and block 15 cells over 1,200 random points match the reference law: mean 4,817 against 4,816, deviation 396 against 397 (**experiment**).
3. **The setup averaged does give a theorem for block 14** ([Theorem C](#51-the-inequality), **proof**). Write the setup in the base-8 digits of the T0 words. For roots whose nonzero rows are independent, the leak $E_1$ is additive in independent words and the image is linear in them. Then the image is uniform given the source, up to an explicit multiplier sum $\Gamma^*$ that depends on the point and the root layout only. This covers the identity root, where T0 determines every setup row.
4. **What is missing is one inequality about the point**: $\Gamma^*$ is small for all but a negligible set of points ([Conjecture E](#54-the-missing-inequality)). An estimate gives $2^{-1590}$. Toy enumeration agrees in trend. I could not prove it; the Schwartz–Zippel bias $11/q^4$ is too coarse by a factor near $q^4$.
5. **Blocks 15, 29 and 6–9 keep an exact obstruction** ([section 6](#6-block-by-block)). Their sources contain a part that is not additive in independent words: the suffix of S1 row 109, or a product of T0 digits with setup words. For blocks 6–9 it enters every source word. The identity root realises all of these.

## 1. What each source depends on

### 1.1 Order of the draws

From [Figure 4 of the paper](../../refs/akita.txt#L2779) and the model (**code**):

1. Setup $U$, root and query are fixed. The L0 nonce search draws the L0 masks. $T_0=MU$.
2. $S_1$ is assembled: response digits (rows 0–59), $E_0$ digits (rows 60–65), T0 digits in base 8 (from row 65 on), and the nonlinear suffix in row 109, positions 128–194 ([history.hpp](../../moving/history.hpp#L151)). $T_1=S_1U$ is committed.
3. The sum-check of fold 0 ends at the **L1 point** $\rho$. It is a fresh oracle output over $K=\mathbb F_{q^4}$, drawn after $S_1$ is bound, once per history. No later retry redraws it.
4. Fold 1 binds $E_1$, the partial opening of $S_1$ at $\rho$ (step 1). Then the L1 nonce search draws the **L1 masks**, 110 of them with 129 bits each, redrawn on every attempt (step 2). The response is $Z_1=\sum_r m_rS_1[r]$.
5. $S_2$ is assembled from the digits of $Z_1$, $E_1$, $T_1$, the quotients and the bits.

In the ideal model $\rho$ and every mask are uniform and independent of $U$, the root and the earlier coins. The L1 pass condition reads $Z_1$ only, so it does not involve $\rho$. All statements below are on the law with one raw proposal per level, which is the law that [marginal.md](../../directl3/marginal.md#the-statement-on-the-initial-law) charges. The charge is nonnegative, so pass and stop indicators may be dropped.

### 1.2 The partial opening

[nextPartials](../../moving/points.hpp#L87) gives, for S1 row $b$ and $j<128$,
$$
 E_1[b]_j=\sum_{h<256}\sum_{i<16}S_1[b,h]_{16j+i}\;\beta_{h,i}(\rho)\in K,\qquad
 \beta_{h,i}=\operatorname{eq}(\rho_{41..48},h)\operatorname{eq}(\rho_{30..33},i).
$$
So each $E_1[b]_j$ is the multilinear extension of a table of 4,096 small integers, at a point of 12 coordinates of $K$. It is **$K$-linear in the S1 digits**, and different $(b,j)$ read disjoint digits. A row gives 128 elements of $K$, that is 512 field words. Each word is split into eight base-16 digits and packed ([prefix.hpp](../../law/prefix.hpp#L10)). One small entry of $S_2$ is one digit plane of the 128 values of one $(b,t)$, where $t<4$ is the coordinate in $K$.

### 1.3 The map

| Block | Source | Setup enters through | Point $\rho$ | L1 masks |
|---|---|---|---|---|
| 14 | digits of $E_1$, rows 64–95 | base-8 digits of T0 images 0–709 (rows 65–95); rows 64–65 also hold fixed $E_0$ digits | yes, 12 coordinates | no |
| 15, big offsets 0–25 | digits of $E_1$, rows 96–108 | base-8 digits of T0 images 710–1023 | yes | no |
| 15, big offsets 26–27 | digits of $E_1[109]$ | the suffix: quotient digits and bits of B0, D0 and both binary stages | yes | no |
| 15, big offsets 28–63 | digits of $T_1[0..3]$ and half of $T_1[4]$ | setup rows 0–3, linearly; multipliers fixed by root and L0 masks | no | no |
| 6–9 | three digit planes of $Z_1$ at positions 128–213 | T0 digits in rows 65–108 at those positions, and the suffix through $m_{109}S_1[109]$ at positions 128–194 | no | yes, all 110 |
| 29 | half of $T_1[108]$, $T_1[109]$ | T0 digits times setup words; suffix times setup words | no | no |
| 29 | consistency quotient $q_1$ | $E_1$ | yes | yes |
| 29 | quotient of the response relation | $T_1$, $Z_1$, setup rows 0–3 | no | yes |
| 29 | quotients of B1, D1; bits; both binary stages | T1 digits times setup; $E_1$ digits times setup; bits of those | yes, through D1 | no |

Block boundaries: $E_1$ digits start at small entry 12,288, T1 digits at 15,808, the quotients at 29,888 ([history.hpp](../../moving/history.hpp#L181), **code**). The response digits fill entries 0–12,287 at 48 entries per position.

## 2. Entropy when the setup is fixed

| Randomness | Bits | Feeds |
|---|---:|---|
| L1 point, 12 coordinates of $K$ | 1,536 | blocks 14, 15, 29 |
| L1 masks, $110\times129$ | 14,190 | blocks 6–9, 29 |
| One image in $R_{128}$ | 4,096 | |
| One block of sources | 524,288 | |

With the setup fixed, an image of block 14 takes at most $q^{48}$ values out of $q^{128}$. It cannot be uniform. Only statements about few coordinates at a time are possible. A fourth moment of a cell energy needs four coordinates, 128 bits, and that fits.

## 3. The source digits over the point, setup fixed

Fix everything except $\rho$. Choose $m$ pairs $(b,j)$ and let $D$ be the $m\times4096$ integer matrix of their tables.

**Theorem A (proof).** Suppose no nonzero $K$-combination of the rows of $D$ is a constant vector. Let $e\in\mathbb F_q^{4m}$ be the coordinates of the $m$ values $E_1[b]_j$ and let $Z$ be uniform on $\mathbb F_q^{4m}$. Then for every $f$,
$$
 |\mathbb E_\rho f(e)-\mathbb E f(Z)|\le\frac{11}{q^4}\,\|\widehat f\|_1 .
$$
*Proof.* This is the [shared-point lemma](../../excess/argument.md#the-shared-point) with twelve variables. A nonzero frequency is $\tau(\sum_ka_kE_1[b_k]_{j_k})=\tau(F(\rho))$ for a fixed nonzero linear $\tau:K\to\mathbb F_q$ and some $a\ne0$, where $F$ is the multilinear extension of $a^{\mathsf T}D$. By hypothesis this table is not constant, so $F$ is not constant. Split off a variable $x$ with $F=p\,x+b$ and $p\ne0$ of degree at most 11. The average over $x$ vanishes unless $p=0$, which has probability at most $11/q^4$ by Schwartz–Zippel. Expand $f$. ∎

For $m\le4$ the hypothesis can be tested on integer minors, as in [openings.md](../../shortspan/openings.md#a-small-binary-test-before-packing). With the [digit bound](../../excess/argument.md#the-digit-spectrum) of 1,200 per centred squared digit, every mixed moment of degree $s\le12$ of source digits differs from the uniform one by at most $(11/q^4)1200^s\le2^{-1.7}$ at $s=12$ and $2^{-83}$ at $s=4$.

**Non-degeneracy.** The hypothesis fails only when a combination of tables is constant. For T0 digit rows this needs a linear relation among digit vectors of length 4,095 and does not occur for uniform T0 words outside a negligible event (**estimate**; the counting of [openings.md](../../shortspan/openings.md#counting-the-expected-kernel-size) would give a bound). A zero or constant table gives a constant word, which the toy check shows.

## 4. The second layer, setup fixed

A cell is a digit plane of $X=\langle s,U_a\rangle$. Coordinate $k$ is
$$
 X_k=\sum_{w<16384}\sum_{d<8}c_{k,w,d}\,\delta_d(e_w(\rho))\bmod q,
$$
with coefficients $c$ taken from the setup row. A character of $X_k$ is a product over all 16,384 words of the functions $g_w(e)=\psi(\sum_dc_{k,w,d}\delta_d(e)/q)$.

**Obstruction 1, Fourier norm.** Theorem A pays for a test $f$ only if $\|\widehat f\|_1\ll q^4/11=2^{124.5}$. Each $g_w$ has unit modulus, so $\|\widehat g_w\|_1\ge1/\max|\widehat g_w|$. For one digit plane the largest coefficient averages $2^{-0.42}$ ([rate.log](rate.log), **toy check** at $p=4093$), so about $2^{-3.4}$ for eight planes (**estimate**). A random function of unit modulus has norm $0.886\sqrt q=2^{15.8}$. In the toy field the measured norm is $0.40\sqrt p$ ([toy_point.log](toy_point.log)). So the bias pays for between 8 and 37 of the 16,384 words. The squared-digit tests of the first layer have norm 1,200 because they depend on one digit. The second layer has no such test.

**Obstruction 2, entropy.** Section 2: 1,536 bits against 4,096. Any proof at a fixed setup is a bound on an exponential sum of digits of polynomial values with arbitrary coefficients. I know no such bound and the library returned none.

**What the numbers say.**

* **Toy check** ([toy_point.log](toy_point.log)). $p=251$, three point coordinates, 16 source words, 8 output coordinates, all $251^3$ points enumerated, four random setups. The energy moments are 11.920, 17.87, 24.1, 927 to 928 against the uniform values 11.920, 17.87, 24.1, 927.0. The $\chi^2$ of one coordinate is at most 306 on 250 degrees of freedom, and of a pair 62,600 to 63,486 on 63,000. The largest character is $6.5\cdot10^{-4}$, at the level $p^{-3/2}=2.5\cdot10^{-4}$ of a random function.
* **Experiment on real cells** ([realstats.log](realstats.log)). Identity root $M[i,i]=1$ for $i<640$, so $T_0[i]=U_i$ and T0 is the setup. Tape, masks and root fixed, 1,200 uniform L1 points, all 80 cells of block 14 and of block 15.

| | Mean | Deviation | Skewness | Kurtosis | Largest pair correlation of 50 |
|---|---:|---:|---:|---:|---:|
| Reference cell | 4,816 | 396.7 | .066 | 2.994 | noise .029 |
| Block 14 | 4,817.1 | 396.4 | .070 | 2.990 | .091 |
| Block 15 | 4,816.1 | 396.3 | .069 | 3.013 | .073 |

  No cell mean is further than 2.6 standard errors from 4,816. The sum of three cells of one plane has deviation 677 against 687 for independent cells. A sample of 1,200 says nothing beyond about three deviations.

So a fixed setup behaves like a random function of the point, and nothing proves it. **This route is a dead end as a proof at a fixed setup.** The point must be combined with the setup.

## 5. Averaging over the setup: a hash in digit coordinates

### 5.1 The inequality

Let $u_x$, $x\in W$, be independent and uniform in $\mathbb F_q$. Let $V$ be a finite abelian group and $B_x:\mathbb F_q\to V$ arbitrary functions. Put
$$
 e=e^\circ+\sum_xB_x(u_x)\in V\quad(\text{the leak}),\qquad s=g(e)\quad(\text{the source}),\qquad
 Y=c(s)+\sum_x\kappa_x(s)\,u_x\in\mathbb F_q^m .
$$
$g$, $c$ and $\kappa$ are arbitrary. For a character $\chi$ of $V$ and $k\in\mathbb F_q$ let
$$
 \Phi_x(\chi,k)=\mathbb E_u\big[\chi(B_x(u))\,\psi(ku/q)\big],\qquad
 \Gamma(k)=\sum_{\chi}\prod_x|\Phi_x(\chi,k_x)|,\qquad
 \Gamma^*=\sum_{\chi\ne1}\prod_x\max_k|\Phi_x(\chi,k)| .
$$

**Theorem C (proof).** For every $h:V\to\mathbb C$ and every $\lambda\in\mathbb F_q^m$,
$$
 \big|\mathbb E[h(e)\,\psi(\lambda\cdot Y/q)]\big|\le\|h\|_\infty\max_{v\in\operatorname{supp}h}\Gamma\big(\lambda\cdot\kappa(g(v))\big).
$$
If the functional $u\mapsto\lambda\cdot\sum_x\kappa_x(g(v))u_x$ is nonzero for every $v$ in the support of $h$, the right side is at most $\|h\|_\infty\Gamma^*$.

*Proof.* Write $k_x(v)=\lambda\cdot\kappa_x(g(v))$. On $\{e=v\}$ the source is $g(v)$, so
$$
 \mathbb E[h(e)\psi(\lambda\cdot Y)]=\sum_vh(v)\,\psi(\lambda\cdot c(g(v)))\,\mathbb E\Big[1_{e=v}\,\psi\Big(\sum_xk_x(v)u_x\Big)\Big].
$$
Expand $1_{e=v}=|V|^{-1}\sum_\chi\chi(e)\overline{\chi(v)}$. The words are independent and $\chi(e)=\chi(e^\circ)\prod_x\chi(B_x(u_x))$, so each expectation is $|V|^{-1}\sum_\chi\overline{\chi(v)}\chi(e^\circ)\prod_x\Phi_x(\chi,k_x(v))$, of modulus at most $|V|^{-1}\Gamma(k(v))$. Sum over the $|V|$ values of $v$. For the second claim, the term $\chi=1$ is $\prod_x1_{k_x=0}$, which is zero when some $k_x\ne0$. ∎

**Consequences (proof).** Let $G\subseteq V$ be a set on which the functional is nonzero for every $\lambda\ne0$, and let $Z$ be uniform on $\mathbb F_q^m$.

* For $v\in G$ and all $y$: $\big|\Pr[e=v,Y=y]-q^{-m}\Pr[e=v]\big|\le\Gamma^*/|V|$.
* For $h$ supported in $G$ and any $f$: $\big|\mathbb E[h(e)f(Y)]-\mathbb E[h(e)]\,\mathbb Ef(Z)\big|\le\|h\|_\infty\,\Gamma^*\sum_{\lambda\ne0}|\widehat f(\lambda)|$.
* $\big||V|\Pr[e=v]-1\big|\le\Gamma^*$ for every $v$.

The source is a function of the leak and the hash key $\kappa(s)$ depends on it. The theorem does not need them to be independent. It needs the leak to be a sum over independent words. It needs no rank or list condition.

**Toy check** ([toy_hash.log](toy_hash.log)). $p=13$, two base-4 digits per word, $n$ setup words that are also the T0 words, a leak in $\mathbb F_p^2$, a source read from the digits of the leak, and an output $\sum_xs_xu_x$. All $13^n$ setups are enumerated. The inequality is asserted for every leak value. With generic weights the median worst conditional character is .96, .47, .20, .13, .03 for $n=3,\ldots,7$, and the distance of (leak, output) from (leak, uniform) falls from .36 to .002. With weights $\beta_{x,l}=4^l$ the leak is a sum of whole words; then a source with equal coefficients on a group makes the output a function of the leak, the conditional character is 1, and $\Gamma=1$ exactly. So the size of $\Gamma$ is a real condition on the weights.

### 5.2 Block 14

**Hypothesis R.** The nonzero rows of the root digit matrix $M$ are linearly independent in both degree-1,024 field factors of $R_{2048}$.

Under R the active T0 images are independent and uniform, and there is an $\mathbb F_q$-linear $P$ such that $U\mapsto(T_0[\text{active}],PU)$ is a bijection. Take as words $u_x$ the field words of the active images and of $PU$. Fix the root, the L0 coins and the L1 point $\rho$.

* $V=K^{G}$, where $G$ is the set of pairs $(b,j)$, $64\le b\le95$, that read at least one digit of an active image.
* $B_x(u)$ puts $d_l(u)\,\beta_{h,i}(\rho)$ at the pair $(b,j)$ of the slot that holds digit $l$ of word $x$, for the eleven base-8 digits $d_l$ ([history.hpp](../../moving/history.hpp#L122), **code**). It is zero for words outside rows 64–95 and for the words of $PU$.
* $e^\circ$ is the contribution of the fixed $E_0$ digits. $g$ is "eight base-16 digits, then pack": the 1,024 small entries of block 14.
* $Y=(\langle s,U_a\rangle)_a$ for any set of rows $a$. It is linear in $U$, hence in the words.

If $s\ne0$ it has a nonzero short entry, which is a unit of $R_{128}$ ([short-entry property](../../carry/argument.md#local-linear-observations), **archive**). The rows $U_a$ are distinct coordinates of $U$, and $U$ is a bijective image of the words. So the functional is nonzero for every $\lambda\ne0$.

**Theorem D (proof, given the value of $\Gamma^*$).** Under R, for every point $\rho$, every bounded $h$ of the block-14 source and every $f$ of the images of block 14 in any rows,
$$
 \big|\mathbb E[h(s)f(Y)]-\mathbb E[h(s)1_{s\ne0}]\,\mathbb Ef(Z)-\mathbb E[h(s)1_{s=0}]f(0)\big|\le\|h\|_\infty\,\Gamma^*(\rho)\,\|\widehat f\|_1 .
$$
Here $\Gamma^*(\rho)$ depends on the point and on which root rows are nonzero, and on nothing else. For a moment of degree four in centred squared digits of the cells, $\|\widehat f\|_1\le1200^4<2^{41}$.

**The identity root.** $M[i,i]=1$ for $i<640$, all else zero. It is a 0/1 digit matrix with one unit per column, which the [row-hash note](../rowhash/rowhash.md#1-setting) takes as honest; I did not re-derive admissibility. It has a zero tail and rank 640, and $T_0[i]=U_i$: T0 is the setup. This is the worst case of [uncovered.md](../images/uncovered.md#52-block-14). It satisfies R with $P$ empty. So Theorem D applies to it.

**Why the earlier obstruction does not apply.** The earlier argument reveals S1 and then needs freedom in the setup row. Here only $E_1$ is revealed. S1 rows 65–95 hold about 50 million bits of T0 digits and $E_1$ of those rows holds 524,288 bits. The setup is not fixed by the leak.

**Roots outside R.** Equal rows are harmless: the word then appears in several slots and $B_x$ adds the weights. More generally any root in which each relevant T0 word is a function of one free word fits. A root with dependent rows of another kind, for example a zero tail of rank 640 with more than 640 nonzero rows in general position, makes each T0 word a linear form in many free words. Its digits are then not additive and the product formula is lost. For such roots the question is **open**.

### 5.3 How large the multiplier is

With $\chi_a(v)=\psi(\tau(\sum_Ga_Gv_G)/q)$ for $a\in K^G$,
$$
 \Phi_x(a,k)=\mathbb E_u\,\psi\Big(\big(ku+\sum_{l<11}d_l(u)\,t_{x,l}(a)\big)/q\Big),\qquad t_{x,l}(a)=\tau\big(a_{G(x,l)}\beta_{x,l}(\rho)\big).
$$
A factor is close to 1 when the digit phase imitates a character of the word. For one digit level this happens when $t/q$ is close to a multiple of $1/8$.

**Toy check** ([rate.log](rate.log)): in $\mathbb F_{4093}$ with four base-8 digits, $F_l(t)=\max_k|\Phi|$ for one level has mean $\log_2F=-0.42$ at every level, exceeds .9 for 18% of the phases and .99 for 2%.

**Estimate.** For the identity root every pair $(b,j)$ with $66\le b\le92$ reads 4,096 digit variables. If the phases of one group behaved independently, the sum over the $q^4$ nonzero $a_G$ would be $2^{128-0.42\cdot4096}=2^{-1603}$, and $\Gamma^*\approx2^{-1590}$ over all groups. A group needs about 305 digit variables for the estimate to fall below 1, that is two active images in its S1 row. Thinner groups can be removed from the leak by revealing their words, at the price of that many words of hash entropy.

The estimate $2^{-1590}$ is far above $q^{-128}$. So Theorem D can give moments of a few coordinates, not a total-variation law for a whole image, unless the estimate improves.

### 5.4 The missing inequality

**Conjecture E.** For every root under R whose groups in rows 64–95 each read at least 1,024 digit variables,
$$
 \Pr_\rho\big[\Gamma^*(\rho)>2^{-200}\big]\le2^{-100}.
$$

A sufficient form: for every $a\in K^\times$ and every group, at least 1,000 of the group's phases $\tau(a\beta_{h,i}(\rho))/q$ lie further than $1/32$ from every multiple of $1/8$. Then each such digit contributes at most .90.

What I tried, and why it does not close (**dead ends**):

* **Character sums over the point.** The joint law of $k$ phases is within $11/q^4$ per frequency. The union over $a$ has $q^4$ terms, so this bias can never pay for it.
* **Change of variables.** With $r_m=\rho_m/(1-\rho_m)$ the weights are $\beta_c=\prod_m(1-\rho_m)\prod_{m\in c}r_m$, and $(a\beta_\varnothing,a\beta_{\{1\}},\ldots,a\beta_{\{12\}})$ is exactly uniform on $K^{13}$. Each element of $K$ gives up to four independent slab conditions. Counting the bad $a$ this way gives an expected number $q^4\cdot2^{-12}\cdot2^{-120}=2^{-4}$ for slabs of density $1/8$. That is below 1 and not negligible. Products of two fresh variables would give the missing factors, but their slab conditions are lattice-point counts for a multiplication matrix, which I could only bound for most multipliers with a polynomial tail.
* **Pigeonhole on disjoint families.** A bad $a$ may miss up to a quarter of the conditions, more than the number of disjoint families of 44 conditions, so no single family is forced.

The statement is about the eq weights alone: for most points, no nonzero multiple of the 4,096 weights lies mostly in a union of eight slabs. It involves neither the setup nor the root. I rate it true with high confidence and unproved.

## 6. Block by block

The table uses the identity root as the concrete honest root. "Additive" means of the form $\sum_xB_x(u_x)$ over independent words, so that Theorem C applies.

| Block | With the setup fixed | With the setup averaged | Exact obstruction on the identity root |
|---|---|---|---|
| 14 | Theorem A for source digits. No cell law. Cells match the reference in the experiment. | Additive. Theorem D, conditional on Conjecture E. | None beyond Conjecture E. |
| 15 | Same for the $E_1$ part. The $T_1$ part is constant. | $E_1[96..108]$ additive, and zero for this root. $T_1[0..4]$ is $\mathbb F_q$-linear in the words, additive. | $E_1[109]$: 32 of the 1,024 source entries are digits of a nonlinear function of the whole setup. This leak has 16,384 bits against 4,096 for the image, so counting cannot pay for it. |
| 6–9 | Only the masks move. Source digit laws as in the archive. No cell law. See the [mask-only experiment](../respcol/respcol.md) for the same question in blocks 0–5. | The T0 digit part of $Z_1$ is additive, with $V$ a group of integers. | Every source word contains $m_{109}S_1[109,j]$ for positions 128–194. The suffix is not additive, and the zero tail removes the [repair](../../response/response.md#which-observations-matter) used by the archive. |
| 29 | Point and masks move $q_1$, the quotients and the bits. | Nothing is additive: $T_1[109]$ is suffix times setup, the quotients are high halves of products, the bits are bits of products. $T_1[108]$ vanishes for this root; for a root with images 990–1011 active it is T0 digits times setup words. | The whole block. |

**Proof that the suffix blocks do not fit (proof).** Theorem C uses independence of the words to factor $\mathbb E\chi(e)\psi(k\cdot u)$. The suffix holds base-8 digits of the high halves of the B0 products $\sum_jU_{88b'+j}\,y_j$, where $y_j$ are T0 digits ([history.hpp](../../moving/history.hpp#L129), **code**). With $T_0=U$ these are digits of quadratic forms in the words. For blocks 6–9 the leak $Z_1[j]$ contains $m_{109}$ times such a slot. No choice of independent coordinates makes it additive, because a digit of a product of two free words depends jointly on both.

**Is the obstruction real or only a limit of the method?** I have no honest root for which a cell of these blocks is far from the reference law. In the experiment the block-15 cells, whose dependence on the point on this root goes only through $E_1[109]$, match the reference (section 4). The obstruction is a limit of proof for now.

## 7. What the one-column charge gets

* **Unconditionally:** nothing new for cells. Theorem A is a statement about source digits.
* **Given Conjecture E:** for roots under R, each cell of block 14 has mixed moments of degree at most four within $2^{41}\Gamma^*$ of the reference, jointly with any function of the block-14 source. That is 80 cells in 80 columns, the columns of [section 3.3 of uncovered.md](../images/uncovered.md#33-how-large-the-union-gets) whose union exceeds 640 images.
* **Jointly inside a column (sketch, not carried out):** put every additive source of the column into the leak. Blocks 12 and 13 depend on the point and fixed digits only. Blocks 16–22 are linear in setup rows 0–3. Blocks 0–5, 10 and 11 are integer-linear in T0 digits. Every column of block 14 also holds a cell of block 7 or 8 (images 76–85), whose source has the suffix. So a joint column statement for block 14 still needs the suffix.
* **Order of work.** The suffix sits in every column of blocks 6–9, 14 and 15. A structural statement about the suffix is worth more than Conjecture E alone.

## 8. Papers

IACR library, 28,217 papers, and the claim graph. Queries used generic terms only: digit decomposition statistics of a uniform ring element; exponential sums and characters of multilinear polynomials; seed-dependent sources and extractors; leftover hashing with leakage that depends on the key; small-bias distributions and sums modulo a prime; local limit theorems for subset sums.

* [Extracting Randomness from Extractor-Dependent Sources](https://eprint.iacr.org/2019/1339) (abstract read). A source that may query the extractor under the same seed can only be handled when the source is computationally bounded. This matches the situation here: a statistical statement must use structure, as Theorem C uses additivity.
* [Seedless Condensers for Efficiently Samplable Sources](https://eprint.iacr.org/2025/1783) and [Leftover Hash Lemma(s) Over Cyclotomic Rings](https://eprint.iacr.org/2025/1080), already cited in [uncovered.md](../images/uncovered.md#papers). A leak of $v$ bits chosen with the seed can fix $v$ output bits. This is the exact shape of the block-15 obstruction: 16,384 bits against 4,096.
* [Multilinear Schwartz-Zippel mod N with Applications to Succinct Arguments](https://eprint.iacr.org/2022/458) was returned for characters of multilinear polynomials. Not read. Nothing sharper than Schwartz–Zippel for the bias of a multilinear polynomial was returned.
* Digit decomposition: [Efficient Lattice Gadget Decomposition Algorithm with Bounded Uniform Distribution](https://eprint.iacr.org/2021/048), [Practical Randomized Lattice Gadget Decomposition](https://eprint.iacr.org/2023/535) and [On Phase Decompositions with Applications to Digit Decomposition](https://eprint.iacr.org/2026/537) (abstract read). They concern randomized or homomorphic decompositions. None gives the joint law of deterministic digits of dependent field elements.
* Subset sums: [Discrete Gaussian Leftover Hash Lemma over Infinite Domains](https://eprint.iacr.org/2012/714) and [Faster Provable Algorithm For Random Modular Subset Sum](https://eprint.iacr.org/2026/3055) treat uniform independent coefficients. Conjecture E needs structured coefficients (products of twelve field elements). No record covers it.

## 9. Reproduction

[replay.sh](replay.sh) takes a directory staged by [stage.sh](../fixed/stage.sh) and an interpreter with numpy. It writes the identity root, relaxes the root-size assertion of the staged model, builds [realcells.cpp](realcells.cpp), and runs [realstats.py](realstats.py), [toy_point.py](toy_point.py), [toy_hash.py](toy_hash.py) and [rate.py](rate.py). Logs: [realstats.log](realstats.log), [toy_point.log](toy_point.log), [toy_hash.log](toy_hash.log), [rate.log](rate.log). Raw energies are in [realcells.out](realcells.out). The real-cell run first checks that the archived point reproduces blocks 14 and 15 of the model's own $S_2$.

## 10. Addendum, 19 December 2026: status after the first version

**Correction to section 5.4 (my error).** The "sufficient form" there is too weak for the stated threshold. One thousand digits at factor .90 give $0.9^{1000}=2^{-152}$ per multiplier, so the sum over $q^4$ multipliers is at most $2^{-24}$, not $2^{-200}$. The coordinator also questions whether a condition on single phases is sufficient at all when a word has several active digit levels. I have not checked that. Read the sufficient form as unverified.

**Superseded calculation.** The original estimate treated each digit separately. Consecutive digits share the same word and can align. See [the full-group argument](../eqweights/eqweights.md) for the corrected multiplier and the gap at row 65.

The original replay reproduced the four logs. This checks the numerical examples only.
