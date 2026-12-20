# The two digit planes of the L3 response inside the L4 input

Private research note, 19 December 2026. Scope: the direct 30-variable fp32 schedule, [catalog line 94](../../refs/schedule-catalog.tsv#L94), 73,231 bytes, unchanged. Nothing here changes the sampler, the setup, the challenge law, the retry budgets, the admission tests or the proof format. This note follows [l4.md](../l4.md) and treats its items 1 and 2: the L4 charge, and the part of the L4 input energy that the selected L3 draw controls.

Labels: **Lean** (checked declaration in [Charge.lean](Charge.lean) or a cited archive file), **written** (proof written here, not machine checked), **certificate** (exact integer computation, or floating point with the margins of section 4.4), **measured** (sampling, not a certificate), **arithmetic**, **conjecture**.

**Scope correction.** The all-minus-sixteen row below is outside the packed alphabet. [The layout review](../../sharedtail/review.md) also excludes an all-minus-eight replacement from the image slots. The examples test arrays in a larger domain.

## Flags

1. **A small bound cannot hold for every digit array.** Take one row of $S_3$ equal to $-16$ throughout, with all other rows zero. For $u_0\le12{,}240{,}062$, the expected pass-weighted excess of the two planes is at least 17 million energy units. [Section 3.3](#33-locked-cells) gives the sign count. Whether an admitted root reaches this array is unknown. This example alone says nothing about how often honest executions exceed the allowance.
2. **The certified bound does not meet the L4 target.** What is proved for every $S_3$ is a second-moment bound. On the three saved witnesses it gives about 650 energy units at $u_0=12{,}240{,}062$, where the charge of section 1 allows between 0.07 and 0.56 in total. The measured value is 0. The gap is the step from second to sixth moments, stated as an exact open inequality in section 5.
3. **Refinement of [l4.md](../l4.md), section 5 item 1.** It says an all-even cell removes low-digit mixing. At base 32 an all-even cell costs exactly $1/2$ per unit of weight in the mean of $U$, at most 57,344 in total. The costly cases are cells whose entries are all multiples of 8 (1,204,224 when the coarser lattice mixes) or of 16 (4,874,240 when it mixes, 19,554,304 when the digit is locked). See section 3.2. This is a refinement, not an error.
4. **A second weak point that l4.md does not list: the spread of the raw energy $W$.** A common offset in the entries of $S_3$ makes the columns of the response coherent and inflates $\operatorname{Var}W$, and through it the spread of $H$. Balanced digits have mean $-1/2$. The rows of the saved witnesses have mean entries between $-0.26$ and $-0.53$. Adding one to every entry of a witness multiplies the deviation of $H$ by 1.27, and rounding every entry down to an even number multiplies it by 2.7 (section 6.2). A row of $-16$ placed inside a dense witness leaves $U$ unchanged and raises the deviation of $H$ from 12,800 to 719,000.
5. **Names.** [planes/](../../planes/README.md) at the archive root is about block 15 of L3 and is unrelated to this directory.
6. **Overlap with the archive.** [single/bounds.json](../../single/bounds.json) and [high/argument.md](../../high/argument.md) already bound $U$ and $H$ of the same L3 response, averaged over the setup in the row 9 comparison, for a 56-entry family of roots. This note fixes $S_3$ and uses only the fresh masks. Section 5.2 explains how the two views fit.
7. **Different normalisation from l4.md, section 2.** Its table of allowed $X$ uses the floor $\eta=.000646$ and an indicator. Section 1 here uses $\eta=0$ and the hinge. The numbers differ for that reason.

No error was found in the archive files read for this note.

## Notation

$S_3$ has 12 rows and 512 positions. The cell $s_{r,p}$ is a polynomial of length 128 with coefficients in $[-16,15]$, in $\mathbb Z[X]/(X^{128}+1)$. Write $\hat s_{r,p}$ for its extension to $\mathbb Z/256$ with $\hat s(n+128)=-\hat s(n)$.

**Mask law.** Twelve independent masks $c_r$. Each has 31 nonzero coefficients $\pm1$. The support is uniform on the first $2^{98}$ supports in colex order and the signs are independent and uniform ([measure.cpp](../measure.cpp), [columnlaw/roots/sim.py](../../columnlaw/roots/sim.py)).

**Response.** A coordinate is $j=(p,i)$ with $i<128$. Then $z_j=\sum_{r<12}\sum_{m<128}c_{r,m}\,v_{j,r,m}$ with $v_{j,r,m}=\hat s_{r,p}(i-m)$. Put $u_j=\mathrm{bal}_{32}(z_j)\in[-16,15]$ and $h_j=(z_j-u_j)/32$. Both are defined for every draw. The draw passes when every $z_j\in[-528,495]$, which is the same as every $h_j\in[-16,15]$.

**Energies.** Weights $w_i=1$ for $i$ divisible by four and $2$ otherwise. $D=\sum_jw_j=114{,}688$ and $\sum_jw_j^2=212{,}992$.

$$
 W=\sum_jw_jz_j^2,\quad U=\sum_jw_ju_j^2,\quad H=\sum_jw_jh_j^2,\quad X=\sum_jw_jz_ju_j,\quad \mathrm{Par}=\sum_jw_j(-1)^{z_j}.
$$

$U$ and $H$ are the packed energies of the two planes as [measure.cpp](../measure.cpp) computes them.

## 1. The L4 charge

### 1.1 Fixed input

Let $q_4(E)$ be the failure probability of one L4 attempt at a legal input of packed energy $E$, with $S=776{,}026{,}197$, $g=.9927$, $e_0=.000149$, $N=4096$. By [orbit.md](../../admissionlaw/orbit.md#retrying-and-integrating) (written, with [encoding.py](../../admissionlaw/encoding.py) as certificate),

$$
 q_4(E)\le 1-g\Bigl(1-e_0-\frac{31E}{S}\Bigr)\qquad\text{for every legal input.}
$$

For $E\le25{,}033{,}103$ this is the cited bound. For larger $E$ the right side exceeds one (arithmetic: $31\cdot25033104>S$).

**Lemma 1 (Lean, `energyCharge`).** For $0\le a<1$ put $E_a=\frac S{31}\bigl(1-e_0-\frac{1-a}g\bigr)$ and $\theta_a=\frac{31g}{S(1-a)}$. Then

$$
 q_4(E)^N\le a^N+\theta_a\,(E-E_a)_+ .
$$

The proof is `exhaustionChord` of [Direct.lean](../../directl3/Direct.lean), solved for $q^N$ (`chord`), and one line of algebra.

| $a$ | $a^{4096}$ | $E_a$ | $\theta_a$ per energy unit |
|---:|---:|---:|---:|
| .98 | $1.16\cdot10^{-36}$ | 24,525,029 | $1.983\cdot10^{-6}$ |
| .99 | $1.33\cdot10^{-18}$ | 24,777,201 | $3.966\cdot10^{-6}$ |
| .995 | $1.22\cdot10^{-9}$ | 24,903,287 | $7.932\cdot10^{-6}$ |
| .997 | $4.53\cdot10^{-6}$ | 24,953,721 | $1.322\cdot10^{-5}$ |

(certificate, [charge.py](charge.py), exact rationals, [charge.log](charge.log).)

### 1.2 Through the L3 selection

Fix a reached history $h$ just before the L3 attempts, with reach indicator $R$. Let $q_3$ be the failure probability of one L3 proposal at $h$. For one raw L3 proposal $c$ let $\mathrm{pass}$ be its pass event and $E_4(h,c)$ the energy of the L4 input it produces if it is the first passing draw. Assume, as [selection.md](../../admissionlaw/selection.md#what-to-measure) does, fresh independent attempts and a successor that depends on the passing draw and not on the rejected ones. Define

$$
 x_a(h)=\mathbb E_c\bigl[1_{\rm pass}\min\{1,\ a^N+\theta_a(E_4-E_a)_+\}\bigr]\le1-q_3 .
$$

**Proposition 2 (written; algebra in Lean).** For every pivot $0\le t<1$, with $A_t=\bigl((1-t)^{N-1}(1+(N-1)t)\bigr)^{-1}$ and $B_t=N/(1+(N-1)t)$,

$$
 \Pr[H_3\lor H_4]\ \le\ A_t\,\mathbb E[1_Rq_3^N]+B_t\Bigl(a^N+\theta_a\,M\Bigr),\qquad
 M=\mathbb E\bigl[1_R\,\mathbb E_c[1_{\rm pass}(E_4-E_a)_+]\bigr].
$$

*Proof.* At a reached history the joint failure is at most $q_3^N+G(q_3)\,x_a(h)$ with $G(q)=1+\dots+q^{N-1}$: the draw of index $i$ is used with probability $q_3^i$, and by Lemma 1 an L4 input of energy $E_4$ exhausts with probability at most the bracket in $x_a$. `jointLoss` of [AdmissionLaw.lean](../../admissionlaw/AdmissionLaw.lean) with $\eta=0$ gives $q_3^N+G(q_3)x\le A_tq_3^N+B_tx$ for $0\le x\le1-q_3$. `averageLoss` integrates over histories. Finally $x_a\le a^N+\theta_a\mathbb E_c[1_{\rm pass}(E_4-E_a)_+]$. $\square$

**Lemma 3 (Lean, `splitAllowance`).** Write $E_4=U+H+P+T+C$ for the planes, the twelve partial openings, the 96 images and the binary suffix. If $C\le c_0$ and $u_0+p_0+t_0+c_0\le E_a$ then

$$
 (E_4-E_a)_+\le(U+H-u_0)_++(P-p_0)_++(T-t_0)_+ .
$$

With $c_0=192\cdot224=43{,}008$ ([orbit.md](../../admissionlaw/orbit.md#sampling-law)) the charge splits into three separate obligations:

$$
 M\le M_{UH}(u_0)+M_P(p_0)+M_T(t_0),\qquad u_0=E_a-43{,}008-p_0-t_0 .
$$

$M_{UH}(u_0)=\mathbb E[1_R\,\mathbb E_c1_{\rm pass}(U+H-u_0)_+]$ is the subject of this note. $T$ is fixed before the L3 search, so $M_T(t_0)=\mathbb E[1_R(1-q_3)(T-t_0)_+]$.

### 1.3 What the charge allows

With $\mathbb E[1_Rq_3^N]\le.004$ assumed (the open L3 target), the total $M$ that keeps $\Pr[H_3\lor H_4]$ below a target is (certificate, [charge.log](charge.log), best pivot on a grid):

| Target | $4096t$ | $A_t$ | $B_t$ | $M$ at $a=.98$ | $a=.99$ | $a=.995$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0.5% | .223 | 1.0220 | 3,350 | 0.137 | 0.068 | 0.034 |
| 0.75% | .629 | 1.1515 | 2,515 | 0.580 | 0.290 | 0.144 |
| 1% | .916 | 1.3045 | 2,139 | 1.128 | 0.564 | 0.281 |

$M$ is in energy units. So the three obligations together may spend well under one energy unit of expected excess, out of an input of about 23.5 million. A mean bound is useless here. Each part needs a tail bound at its allowance.

**The allowance $u_0$** (arithmetic on the numbers of [l4.md](../l4.md), section 4; the image and partial figures are stand-ins, not bounds):

| Images $t_0$ | Partials $p_0$ | $u_0$ at $a=.98$ | $a=.99$ | $a=.995$ |
|---|---|---:|---:|---:|
| 12 times the proved row 9 bound, 12,354,864 | uniform-digit mean 1,384,320 | 10,742,837 | 10,995,009 | 11,121,095 |
| largest measured, 11,109,811 | uniform-digit mean | 11,987,890 | 12,240,062 | 12,366,148 |
| largest measured | twice the uniform-digit mean | 10,603,570 | 10,855,742 | 10,981,828 |

The mean of $U+H$ on the saved witnesses is 11,019,000 to 11,020,000 with deviation 37,600. Consequences (arithmetic):

* If the images are charged at twelve times the row 9 bound, $u_0$ is below the mean of $U+H$ for $a\le.99$ and 101,000 above it at $a=.995$. The image allowance has to come down to within about one percent of its measured level before the L4 charge can be met at all.
* The whole slack is $E_a-43{,}008$ minus the three typical values, about 1.25 million at $a=.99$. It is shared by the three allowances.
* At $u_0=12{,}240{,}062$ the planes have 1.22 million of room, 32 deviations of $U+H$.

## 2. Exact laws of one coordinate

### 2.1 The mask law as a mixture

**Lemma 4 (certificate).** The first $2^{98}$ supports in colex order are the disjoint union of 30 families. Family $f$ has fixed top elements $F_f$ and a uniform $t_f$-subset of $[0,n_f)$. The first family is all 31-subsets of $[0,126)$ and has mass $\omega_0=\binom{126}{31}/2^{98}=.881223$. Coordinate 127 is never used. Also $\kappa=\binom{128}{31}/2^{98}<1.538355$.

This is the greedy expansion of $2^{98}$ in binomial coefficients. [checks.py](checks.py) verifies the general statement exhaustively for 476 limits on six small sizes and the full-size totals. [bound.py](bound.py) rechecks that the inclusion counts sum to $31\cdot2^{98}$. The sampler in [planes.cpp](planes.cpp) rejects on the rank and shares no code with the decomposition.

### 2.2 Characters

For an integer vector $B$ of length 128 and one mask $c$,

$$
 \psi(B)=\mathbb E\,e^{2\pi i\langle B,c\rangle/32}=\frac1{2^{98}}\sum_f\ \prod_{m\in F_f}\cos\frac{2\pi B_m}{32}\ \cdot\ e_{t_f}\Bigl(\cos\frac{2\pi B_m}{32}:m<n_f\Bigr),
$$

with $e_t$ the elementary symmetric polynomial (written: average the signs first, then use Lemma 4). It is real. The character of coordinate $j$ at frequency $k$ is $\varphi_j(k)=\mathbb E\cos(2\pi kz_j/32)=\prod_r\psi(k\,v_{j,r})$. [planes.cpp](planes.cpp) evaluates it for all 65,536 coordinates and $k\le16$ by one prefix recursion per row, together with its derivative in the angle.

### 2.3 First moments, for every $S_3$

**Theorem 5 (written; evaluation is a certificate).** For every $S_3$:

1. $\mathbb Eu_j^2=\frac{171}2+\sum_{k=1}^{31}\hat g_k\,\varphi_j(k)$ with $\hat g_k=(-1)^k/(2\sin^2(\pi k/32))$. In particular $\hat g_{16}=\frac12$ and $\sum_{k\ne0}|\hat g_k|=\frac{341}2$.
2. $\mathbb Ez_j^2=\sum_{r,m}\pi_m v_{j,r,m}^2$ with $\pi_m$ the inclusion probability of coordinate $m$.
3. $\mathbb E[z_ju_j]=-2\sum_{k=1}^{15}\beta_k\,\varphi_j'(2\pi k/32)$, where $\beta_k$ is the sine coefficient of $\mathrm{bal}_{32}$ and $\varphi_j'$ the derivative in the angle.
4. $1024H=W+U-2X$ on every draw (Lean, `highPlane`). Hence $\mathbb EH=(\mathbb EW+\mathbb EU-2\mathbb EX)/1024$.

*Proof.* The function $g(x)=\mathrm{bal}_{32}(x)^2$ on $\mathbb Z/32$ is even with mean $171/2$. Its second difference is $2-64\cdot1_{x=16}$, which gives $\hat g_k$ (checked numerically for every $k$ in [checks.py](checks.py)). Item 1 is the Fourier expansion. Item 2 uses that the signs are centred. For item 3 the even part of $\mathrm{bal}_{32}$ and the constant pair with the odd variable $z_j$ to zero because $z_j$ is symmetric, and $\mathbb E[z\sin(\vartheta z)]=-\varphi'(\vartheta)$. Item 4 is $z=32h+u$ squared. $\square$

When the characters are negligible this gives $\mathbb EU=\frac{171}2D=9{,}805{,}824$, $\mathbb EX=0$ and $\mathbb EH=(\mathbb EW+\mathbb EU)/1024$. So the high plane is not $W/1024$ plus an unknown rounding term. It is $W/1024$ plus $U/1024\approx9{,}576$.

A universal consequence of item 2: $\mathbb EW\le62\,E_3$, since $\sum_m\pi_m=31$ and a shifted cell has weighted energy at most twice its energy. The typical value is $31\cdot\frac74E_3$.

### 2.4 Second moment of the raw energy, for every $S_3$

Index the 1,536 signed-shift columns by $c=(r,m)$ and let $G$ be their weighted Gram matrix, $G_{cc'}=\sum_jw_jv_{j,c}v_{j,c'}$. Let $\pi_{cc'}$ be the probability that both columns are selected: the product $\pi_c\pi_{c'}$ across rows, and the exact pair count over $2^{98}$ inside a row.

**Theorem 6 (written; exact integer certificate).**

$$
 \mathbb EW=\sum_c\pi_cG_{cc},\qquad
 \operatorname{Var}W=\sum_{c,c'}(\pi_{cc'}-\pi_c\pi_{c'})G_{cc}G_{c'c'}+2\sum_{c\ne c'}\pi_{cc'}G_{cc'}^2,
$$

with $\pi_{cc}=\pi_c$.

*Proof.* Given the supports, $W=\sum_{c\in S}G_{cc}+\sum_{c\ne c'\in S}\varepsilon_c\varepsilon_{c'}G_{cc'}$. The second sum has mean zero given $S$, is uncorrelated with the first, and has conditional variance $2\sum_{c\ne c'\in S}G_{cc'}^2$. $\square$

[planes.cpp](planes.cpp) computes $G$ in integers and [bound.py](bound.py) evaluates both formulas in exact integers over $2^{196}$. On every input of section 6 the exact deviation of $W$ agrees with the sampled one to within 0.3 percent.

## 3. Which $S_3$ weaken the low digit

### 3.1 The mechanism

A character stays large only when the masks cannot move $kz_j$ around the circle. By Lemma 7 below, $|\psi(B)|\le\kappa\,(\text{mean of }|\cos(2\pi B_m/32)|)^{31}$, so a row contributes decay at frequency $k$ only through entries with $kx\not\equiv0\bmod16$. The exact value needs no such bound: section 2.2 computes it.

### 3.2 Lattice cells

Call frequency $k$ *frozen* at position $p$ when $kx\equiv0\bmod32$ for every entry $x$ of every row at $p$. Then $\cos(2\pi kz_j/32)=1$ on every draw.

**Proposition 8 (written).** Suppose every entry at position $p$ in all twelve rows is divisible by $2^e$, $0\le e\le4$. Then the $2^e-1$ nonzero multiples of $32/2^e$ are frozen and

$$
 \mathbb Eu_j^2=\frac{171}2+\frac{4^e-1}6+\sum_{k\not\equiv0\bmod 32/2^e}\hat g_k\varphi_j(k).
$$

If the remaining characters vanish, $u_j$ is uniform on the multiples of $2^e$ in $[-16,15]$.

*Proof.* $\sum_{l=1}^{2^e-1}\hat g_{32l/2^e}$ is the mean of $g$ over the multiples of $2^e$ minus $171/2$, which is $(1024+2\cdot4^e)/12-171/2$ ([checks.py](checks.py), exact). $\square$

| Every entry of the cell divisible by | Mean of $u^2$ when the rest mixes | Extra per unit weight | Extra if all 512 positions do it |
|---:|---:|---:|---:|
| 1 | 85.5 | 0 | 0 |
| 2 | 86 | 0.5 | 57,344 |
| 4 | 88 | 2.5 | 286,720 |
| 8 | 96 | 10.5 | 1,204,224 |
| 16 | 128 | 42.5 | 4,874,240 |

So all-even cells are covered at a cost of at most 57,344, which is 1.5 deviations of $U+H$. Multiples of 4 cost a quarter of the slack. Multiples of 8 cost all of it. These are the values when the coarser lattice mixes fully. Section 3.3 gives the case where it does not.

### 3.3 Locked cells

If an odd number of rows are constantly $-16$ and the rest are zero, each coordinate is an odd multiple of 16. The balanced low digit is always $-16$. Hence $U=256\cdot114{,}688=29{,}360{,}128$.

For **one** such row fix its support. At coefficient $i$, exactly one pattern of the 31 signs makes all the contributions $+16$. With $m$ signs different from that pattern the response is $496-32m$. It leaves $[-528,495]$ exactly when $m=0$. All 512 positions have the same row, so the 128 coefficients exclude at most 128 sign strings among $2^{31}$. No independence across positions is needed. For $H\ge0$ and $u_0\le12{,}240{,}062$,
$$
 \mathbb E[1_{\rm pass}(U+H-u_0)_+]\ge (1-128/2^{31})(29{,}360{,}128-12{,}240{,}062)>17{,}000{,}000.
$$
[Charge.lean](Charge.lean) proves the digit identity, pass criterion and mean lower bound (`row16Digit`, `row16Pass`, `row16Excess`). The last theorem models uniform signs at fixed support with a pattern per coefficient and nonnegative high energy. The identification with the constant array and averaging over supports are written arguments. The [structured input](structured.py) only tests a fixed array.

### 3.4 Sparse cells and repeated cells

* **Sparse cells lower the mean.** $|u_j|\le|z_j|$, so $\mathbb Eu_j^2\le\mathbb Ez_j^2$ and $U\le W$ on every draw. A cell with little energy cannot raise $U$ above the uniform value. For inputs of small energy the branch $U+H\le\frac{257}{256}W$ of Theorem 9 applies.
* **Few active rows weaken pair mixing, not the mean.** With one dense active row the one-coordinate characters are still below $10^{-9}$ and $\mathbb EU$ is the uniform value, but the pair bound of section 4 reaches 0.0014 and the certified deviation of $A$ is 47,283 against 35,395 (input `onerow`).
* **Repeated cells inflate the variance.** If all 512 positions carry the same cells, the 512 columns of the response coincide, $U$ is 512 copies of one column and its deviation is 800,275 instead of 35,400 (input `repeat`, measured). The mean is unchanged. The pair sum of section 4 detects this: it certifies a deviation of at most 812,371.
* **Linear relations among three or more cells** over $(\mathbb Z/32)[X]/(X^{128}+1)$ with sparse coefficients leave means and pair covariances unchanged and change third and higher joint moments. Nothing in this note detects them. This is the content of the open inequality in section 5.

### 3.5 The condition, and the cost of the excluded case

The condition that Theorem 9 uses is numerical and exact: the centre $c(S_3)$ and the spread $\sigma(S_3)$ computed from $S_3$. An input is covered at allowance $u_0$ when $\sigma^2/(4(u_0-c))$ fits its share of $M$. For an input that is not covered the only bound that holds without further information is the trivial one: its L4 attempts are charged as lost, at a cost of $B_t$ times the reached mass of such histories times their pass rate. Bounding that mass is a statement about the setup and the root, outside this note.

## 4. The bound that holds for every $S_3$

### 4.1 Two row bounds

**Lemma 7 (written).** For every integer vector $B$ of length 128:

1. $|\psi(B)|\le\min\{1,\ \kappa\,\mu(B)^{31}\}$ with $\mu(B)=\frac1{128}\sum_m|\cos(2\pi B_m/32)|$.
2. If every $B_m\equiv0\bmod16$ and $o$ of them are $\equiv16\bmod32$, then $|\psi(B)|\le\omega_0\max_{o-2\le o'\le o}|K_{31}(o';126)|/\binom{126}{31}+1-\omega_0$, with $K_{31}(o;126)=\sum_i(-1)^i\binom oi\binom{126-o}{31-i}$.

*Proof.* Averaging signs gives $\psi(B)=\mathbb E_S\prod_{m\in S}\cos(2\pi B_m/32)$. For item 1 take absolute values. The law of $S$ is uniform on a subset of all 31-subsets of density $1/\kappa$, so the mean of a nonnegative function is at most $\kappa$ times its mean over all 31-subsets, and Maclaurin's inequality bounds that by $\mu^{31}$. For item 2 the product is $(-1)^{|S\cap O|}$ with $O$ the set counted by $o$. In the first family $S$ is a uniform 31-subset of $[0,126)$, the set $O\cap[0,126)$ has between $o-2$ and $o$ elements, and the average is the Krawtchouk ratio at that number. The other families have total mass $1-\omega_0$. $\square$

**Lemma 10 (written).** For $j=(p,i)$, $j'=(p',i')$ and $d=i'-i$, the numbers $\mu(kv_{j,r}+lv_{j',r})$ and $o$ depend on $(i,i')$ only through $d$:
$\mu=\frac1{128}\sum_{n<128}\bigl|\cos\frac{2\pi}{32}\bigl(k\hat s_{r,p}(n)+l\hat s_{r,p'}(n+d)\bigr)\bigr|$.
Also $\mu$ depends on $k,l$ only modulo 16.

*Proof.* Substitute $n=i-m$. The summand has period 128 in $n$ because both extensions change sign together, so a window of 128 consecutive $n$ may be moved to $[0,128)$. Adding 16 to $k$ adds a multiple of $\pi$ to the angle. $\square$

### 4.2 Statement

Let $K=\{1,\dots,31\}\setminus\{16\}$ and $A=\sum_jw_j\sum_{k\in K}\hat g_k\cos(2\pi kz_j/32)$, so that $U=\frac{171}2D+A+\frac12\mathrm{Par}$. Define

* $V_{\rm diag}=\sum_jw_j^2\sum_{k,l\in K}\hat g_k\hat g_l\bigl(\varphi_j(k+l)-\varphi_j(k)\varphi_j(l)\bigr)$;
* $\Phi=\sum_jw_j\sum_{k\in K}|\hat g_k\varphi_j(k)|$ over frequencies not frozen at the position of $j$;
* $\Pi=\sum_{j\ne j'}w_jw_{j'}\sum_{k,l\in K}|\hat g_k\hat g_l|\,\rho_{jj'}(k,l)$ over frequencies not frozen at either position, where $\rho_{jj'}(k,l)=\prod_r\rho_r$ and $\rho_r$ is the bound of Lemma 7 for $B=kv_{j,r}+lv_{j',r}$, item 2 when it applies and item 1 otherwise;
* $\sigma_A^2=V_{\rm diag}+\Phi^2+\Pi$ and $\sigma_W^2=\operatorname{Var}W$ from Theorem 6.

**Theorem 9 (written; evaluation is a certificate).** For every $S_3$, every $\theta>0$ and every $u_0$, with $\alpha=1+\frac{1+\theta}{1024}$ and $\beta=\frac{1+1/\theta}{1024}$,

$$
 \mathbb E_c\bigl[1_{\rm pass}(U+H-u_0)_+\bigr]\le\min\left\{\frac{(\alpha\sigma_A+\beta\sigma_W)^2}{4(u_0-c)},\ \frac{(257/256)^2\sigma_W^2}{4(u_0-c_W)}\right\},
$$

$$
 c=\alpha\Bigl(\tfrac{171}2D+\tfrac12D+\mathbb EA\Bigr)+\beta\,\mathbb EW,\qquad c_W=\tfrac{257}{256}\mathbb EW,
$$

where a term is read as $+\infty$ when its denominator is not positive.

### 4.3 Proof

*Step 1, pointwise.* By `highLinear` (Lean) summed with the weights, $1024H\le(1+1/\theta)W+(1+\theta)U$, so $U+H\le\alpha U+\beta W$. Since $\mathrm{Par}\le D$, $U\le\frac{171}2D+\frac12D+A$. Hence $U+H-c\le\xi:=\alpha(A-\mathbb EA)+\beta(W-\mathbb EW)$.

For the second branch, $|u_j|\le|z_j|$ and $|h_j|\le|z_j|/16$: if $h_j=0$ then $u_j=z_j$, and if $h_j\ne0$ then $|z_j|\ge32|h_j|-16\ge16|h_j|$ and $|z_j|\ge16\ge|u_j|$. So $U+H\le\frac{257}{256}W$.

*Step 2, hinge.* By `hingeSecond` (Lean), $4t(\xi-t)_+\le\xi^2$ with $t=u_0-c>0$. Drop the indicator, take expectations and use Minkowski: $\mathbb E\xi^2\le(\alpha\|A-\mathbb EA\|_2+\beta\|W-\mathbb EW\|_2)^2$.

*Step 3, variance of $A$.* $K$ is symmetric and the characters are real, so
$\operatorname{Var}A=\sum_{j,j'}w_jw_{j'}\sum_{k,l\in K}\hat g_k\hat g_l\,\mathrm{Cov}_{jj'}(k,l)$ with
$\mathrm{Cov}_{jj'}(k,l)=\prod_r\psi(kv_{j,r}+lv_{j',r})-\varphi_j(k)\varphi_{j'}(l)$.
For $j=j'$ the product is $\varphi_j(k+l)$, which gives $V_{\rm diag}$ exactly. For $j\ne j'$: if $k$ is frozen at $j$ or $l$ at $j'$ one factor is constant and the covariance is zero. Otherwise $|\mathrm{Cov}|\le\rho_{jj'}(k,l)+|\varphi_j(k)||\varphi_{j'}(l)|$ by Lemma 7. The second parts sum to at most $\Phi^2$. $\square$

*How $\Pi$ is evaluated.* By Lemma 10 the sum runs over pairs of positions $p\le p'$, shifts $d$ and residues of $(k,l)$ modulo 16, with multiplicity $2\sum_{i'-i=d}w_iw_{i'}$ and frequency weights $(|\hat g_a|+|\hat g_{a+16}|)(|\hat g_b|+|\hat g_{b+16}|)$. In the case of Lemma 7, item 2, the largest of the four lifts is used. A frequency frozen for the residue $a$ is frozen for $a+16$ as well, since freezing forces every entry to be even. The product over rows stops once it is below $10^{-14}$, which only enlarges the bound.

### 4.4 Arithmetic

Exact integers: the family decomposition, the Gram matrix, $\mathbb EW$, $\operatorname{Var}W$, every sample. Double precision: the characters, $V_{\rm diag}$, $\Phi$, $\Pi$. Margins: each table entry of $|\cos|$ is raised by $10^{-15}$, each row factor by a factor $1+10^{-12}$, and each of $\sigma_A^2$, $\sigma_A$, $\sigma_W$, $c$ and the spread by $1+10^{-9}$. The recursion for one row character adds at most $126\cdot31$ products of numbers of modulus at most one before division by $2^{98}$. I estimate its absolute error below $10^{-12}$, which moves $V_{\rm diag}$ by less than 0.1 against a margin of 1.25. This is an estimate, not interval arithmetic. I label the evaluation a certificate with floating-point margins. Independent evidence: the exact means and the exact deviation of $W$ agree with 200,000 samples on all sixteen inputs.

### 4.5 What the theorem does and does not give

It is sharp at second order. On the saved witnesses the certified $\sigma_A$ is 35,395 and the measured deviation of $U$ is 35,346 to 35,457. Its loss is the Chebyshev step: 650 energy units where the measured sixth moment indicates about 0.001. It also loses 272,000 of centre: 215,000 from the triangle inequality for $H$ and 58,000 from the parity term.

## 5. What would close the gap

### 5.1 The open inequality

**Lemma 11 (Lean, `hingeFourth`, `hingeSixth`).** $256t^3(y-t)_+\le27y^4$ and $46656\,t^5(y-t)_+\le3125\,y^6$ for $t\ge0$.

So a bound on the sixth central moment of $U+H$ gives $\mathbb E(U+H-u_0)_+\le\frac{3125}{46656}\,m_6/(u_0-\mathbb E(U+H))^5$. With the measured sixth root of 59,400 (it is $15^{1/6}$ deviations, the Gaussian value) this is 0.0011 at $u_0=12{,}240{,}062$ and 0.11 at 11,500,000 (measured moments, not a bound).

Expanding the sixth moment of $A$ as in step 3 gives a sum over six-tuples of coordinates and frequencies. The tuples that pair off perfectly give $15V_{\rm diag}^3$ up to lower order.

**Open inequality.** For the $S_3$ of reached histories, or on average over them,

$$
 T_6(S_3)=\sum_{\substack{(j_a,k_a)_{a\le6}\\ \text{not perfectly paired}}}\ \prod_aw_{j_a}|\hat g_{k_a}|\ \Bigl|\prod_r\psi\Bigl(\sum_ak_av_{j_a,r}\Bigr)\Bigr|\ \le\ \epsilon\cdot15\,V_{\rm diag}^3
$$

with a small $\epsilon$, together with the same statement for the sixth central moment of $W$.

Why it is open. There are more than $10^{37}$ of them and the pair sum already takes $7.5\cdot10^9$ evaluations and about 100 seconds on 30 cores per input, so enumeration is out. A rank condition on the cells does not suffice, because Lemma 7 needs the combined row to have many entries away from multiples of 16, not just to be nonzero. I tried to replace the absolute values by a positive-definite majorant and sum the tuples in closed form. The sum then becomes a sixth moment of the same kind under another sparse mask law, so nothing is gained. The entropy method and bounded differences fail because one sign of one mask moves all 65,536 low digits. I see no route for a fixed $S_3$. This is a conjecture about honest $S_3$, with the repeated-cell and relation examples of section 3.4 as the known ways it can fail.

The $W$ half is easier (written remark, not computed): given the supports, $W$ minus its trace part is a Rademacher chaos of degree two, whose $q$-th moment norm is at most $q-1$ times its second, so a bound on the Frobenius norm of the off-diagonal Gram block over all supports would give all moments of $W$.

### 5.2 One uniform row closes the low plane

**Proposition 12 (written).** Suppose one row of $S_3$ consists of independent uniform digits in $[-16,15]$, independent of the other rows and of the masks. Then for every fixed mask tuple the low digits $u_j$ are independent and uniform on $[-16,15]$. Consequently, for $t>0$,

$$
 \Pr\Bigl[U\ge\tfrac{171}2D+t\Bigr]\le\exp\Bigl(-\frac{t^2}{2v+\frac23\cdot341\,t}\Bigr),\quad v=212{,}992\cdot\tfrac{23529}4,\qquad
 \mathbb E\Bigl(U-\tfrac{171}2D-t\Bigr)_+\le\tfrac{341}2D\cdot(\text{the same}).
$$

*Proof.* A mask has 31 coefficients $\pm1$, so its value at $X=1$ is odd and it is congruent to 1 modulo the ideal $(2,X+1)$ of $(\mathbb Z/32)[X]/(X^{128}+1)$. That ideal is nilpotent, so the mask is a unit. Multiplication by a unit preserves the uniform law on the ring, so the uniform row contributes a uniform element at every position, independent across positions, whatever the other rows are. The tail is Bernstein's inequality for independent terms $w_ju_j^2$ with variance $w_j^2\cdot23529/4$ and centred range at most 341. $\square$

At $t=300{,}000$ the expected excess is below $1.3\cdot10^{-8}$ energy units and at $t=400{,}000$ below $10^{-19}$ (arithmetic). This is the statement that a setup argument should aim at: the archive's row 9 comparison ([high/rounding.md](../../high/rounding.md), first paragraph) supplies such a row at a likelihood cost for its 56-entry family, and [single/bounds.json](../../single/bounds.json) is that calculation. For arbitrary roots no such row is known.

Under Proposition 12 the planes split as $(U+H-u_0)_+\le(\alpha U-u_1)_++(\beta W-w_1)_+$ with $u_1+w_1=u_0$, and the remaining term is the tail of $W$. [high/argument.md](../../high/argument.md) names the law of $W$ as its own next target, so that part is open in the archive too.

## 6. Results

All figures come from [bound.log](bound.log). Each input has 200,000 raw proposals from 16 fixed streams. *Exact* means the certificate. *Measured* means sampling. The expected excess is over raw proposals and includes the pass indicator.

### 6.1 The three saved witnesses

| | constant | alternating | field |
|---|---:|---:|---:|
| $E_3$ | 22,717,689 | 22,738,482 | 22,738,340 |
| Pass rate, measured | 93.05% | 93.01% | 92.99% |
| $\mathbb EU$, exact | 9,805,824.000 | 9,805,824.000 | 9,805,824.000 |
| $U$ mean, measured | 9,805,808 | 9,805,728 | 9,805,983 |
| $\mathbb EH$, exact | 1,213,121.07 | 1,214,224.73 | 1,214,222.47 |
| $H$ mean, measured | 1,213,145 | 1,214,214 | 1,214,192 |
| Deviation of $W$, exact | 13,057,526 | 13,081,226 | 12,393,236 |
| Deviation of $W$, measured | 13,055,830 | 13,072,791 | 12,395,705 |
| Largest one-coordinate character | $5.7\cdot10^{-115}$ | $2.8\cdot10^{-112}$ | $3.0\cdot10^{-112}$ |
| Pair sum $\Pi$ against $V_{\rm diag}=1.2528\cdot10^9$ | 0.104 | 0.105 | 0.104 |
| $\sigma_A$, certified | 35,395 | 35,395 | 35,395 |
| Deviation of $U$, measured | 35,346 | 35,443 | 35,457 |
| Centre $c$, certified | 11,291,683 | 11,292,886 | 11,292,883 |
| $U+H$ mean and deviation, measured | 11,018,953 ± 37,594 | 11,019,942 ± 37,697 | 11,020,175 ± 37,497 |
| Largest $U+H$ among passing samples | 11,209,820 | 11,234,559 | 11,188,267 |

Certified bound on $\mathbb E_c[1_{\rm pass}(U+H-u_0)_+]$ against the measured value, in energy units:

| $u_0$ | | constant | alternating | field |
|---:|---|---:|---:|---:|
| 11,500,000 | certified | 2,965 | 2,985 | 2,898 |
| | measured | 0 | 0 | 0 |
| | from measured sixth moment | 0.114 | 0.120 | 0.113 |
| 12,000,000 | certified | 872 | 874 | 849 |
| | measured | 0 | 0 | 0 |
| | from measured sixth moment | 0.0032 | 0.0034 | 0.0032 |
| 12,240,062 | certified | 651 | 653 | 634 |
| | measured | 0 | 0 | 0 |
| | from measured sixth moment | 0.0011 | 0.0011 | 0.0011 |
| 12,500,000 | certified | 511 | 512 | 497 |
| | measured | 0 | 0 | 0 |
| | from measured sixth moment | 0.0004 | 0.0004 | 0.0004 |

A measured 0 means no sample exceeded $u_0$. With 200,000 samples that says nothing below about $10^{-5}$ in probability. The exact means differ from the sampled ones by at most 2.0 standard errors over the nine comparisons.

### 6.2 Structured inputs

All are built from the constant witness by [structured.py](structured.py). They are tests of the mathematics. None is claimed to be reachable.

| Input | Construction | Pass | $\mathbb EU$ exact | Dev. $U$ measured | $\sigma_A$ certified | $\mathbb EH$ exact | Dev. $H$ measured | Dev. $W$ exact | Excess at 12,240,062, measured | certified |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `even` | every entry rounded down to even | 90.56% | 9,863,168 | 35,857 | 35,903 | 1,245,138 | 33,978 | 34,671,379 | 0 | 1,466 |
| `even0` | every entry rounded to nearest even | 91.61% | 9,863,168 | 35,861 | 35,903 | 1,231,579 | 15,226 | 15,483,280 | 0 | 751 |
| `mult4` | rounded down to a multiple of 4 | 74.70% | 10,092,544 | 37,903 | 37,833 | 1,385,193 | 120,176 | 122,576,268 | 0.557 | 13,350 |
| `mult4c` | rounded to nearest multiple of 4 | 89.46% | 10,092,544 | 37,833 | 37,833 | 1,255,589 | 14,575 | 14,614,098 | 0 | 1,081 |
| `mult8` | rounded down to a multiple of 8 | 15.02% | 11,010,048 | 44,401 | 44,305 | 1,949,687 | 454,586 | 463,529,153 | 56,730 | none |
| `mult8c` | rounded to nearest multiple of 8 | 82.66% | 11,010,048 | 44,397 | 44,305 | 1,308,318 | 17,311 | 16,509,346 | 65,040 | none |
| `mult16` | odd entries to $-16$, even to 0 | 0.00% | 14,680,064 | 59,319 | 59,073 | 5,089,765 | 2,015,740 | 2,055,105,905 | 0 | none |
| `offset` | one added to every entry | 92.54% | 9,805,824 | 35,432 | 35,395 | 1,220,809 | 16,295 | 16,603,907 | 0 | 760 |
| `row16` | one row of $-16$, other rows zero | 100.00% | 29,360,128 | 0 | 20,760,662 | 917,504 | 731,073 | 725,346,538 | 18,040,000 | none |
| `row16mix` | one row of $-16$ inside the witness | 34.54% | 9,805,824 | 35,401 | 35,395 | 2,012,973 | 718,749 | 735,996,370 | 94.8 | 1,880,000 |
| `repeat` | all 512 positions equal | 99.95% | 9,805,824 | 800,275 | 812,371 | 1,339,854 | 173,059 | 176,290,693 | 36,850 | 314,200 |
| `onerow` | one active row | 100.00% | 9,805,824 | 35,424 | 47,283 | 139,955 | 1,526 | 1,516,545 | 0 | 282 |
| `thin` | one active row, two coefficients per cell | 100.00% | 1,185,799 | 26,577 | 23,616,509 | 3 | 2 | 26,558 | 0 | 16.1 |

Over all sixteen inputs the exact means of $U$, $H$ and $W$ differ from the sampled means by at most 2.0 standard errors in 48 comparisons, and the exact deviation of $W$ from the sampled one by at most 0.23 percent. "none" means the certified centre is above $u_0$. For `mult16` no proposal passes, so the excess with the pass indicator is 0. For `thin` the certified value comes from the small-energy branch.

Readings.

* **Lattices and $U$.** The exact means are the values of Proposition 8: 9,863,168 for even entries, 10,092,544 for multiples of 4, 11,010,048 for multiples of 8 and 14,680,064 for multiples of 16, each equal to $D$ times the table of section 3.2, and the samples agree. The pair sum stays below $2\cdot10^4$ against $V_{\rm diag}\ge1.25\cdot10^9$ because Lemma 7, item 2, handles the parity-type frequencies. So the certificate covers these lattices. At multiples of 8 the mean of $U+H$ is 12.32 million, above $u_0$, and the measured excess at 12,240,062 is 65,000 for `mult8c`.
* **Offsets and $H$.** The inputs `even`, `mult4`, `mult8` round down, which adds a common offset of $-1/2$, $-3/2$, $-7/2$. Their $W$ deviations are 2.7, 9.4 and 35 times the witness value, and at multiples of 8 only 15 percent of the proposals pass. The inputs `even0`, `mult4c`, `mult8c` round to nearest and `offset` adds one to every entry with no lattice. Rounding to nearest leaves the deviation of $H$ at 14,600 to 17,300, close to the witness value 12,800, so the lattice alone does not spread $H$. The offset alone does: `offset` has the uniform $U$ and a deviation of $H$ of 16,295. The exact $\operatorname{Var}W$ of Theorem 6 tracks all of these.
* **`row16`.** The counterexample of flag 1. $U$ is constant at 29,360,128.
* **`row16mix`.** The same row inside the dense witness. The other rows mix the low digit completely and $U$ is at its uniform value. The damage is in $H$: its deviation is 718,749 and the measured excess at 12,240,062 is 95 energy units.
* **`repeat`.** Mean unchanged, deviation of $U$ 800,275, certified 812,371. Measured excess 36,850 at 12,240,062.
* **`onerow` and `thin`.** Low energy. The first is covered with a doubled variance. The second is covered by the branch $U+H\le\frac{257}{256}W$.

## 7. What remains

**For the planes.** (a) The open inequality of section 5.1, or a setup argument that supplies the uniform row of Proposition 12 for arbitrary roots. (b) The tail of $W$ over fresh masks: exact mean and variance are here, higher moments need the Gram bound of section 5.1. (c) A sharper centre: replacing the triangle inequality for $H$ by the exact identity $1024H=W+U-2X$ needs the variance of $X$, which is a pair sum with a linear multiplier as in [high/rounding.md](../../high/rounding.md), section 2. It would recover about 215,000 of allowance. (d) The mass of reached histories whose $S_3$ is not covered, section 3.5.

**Partial openings, not part of this task.** $M_P(p_0)=\mathbb E[1_R\mathbb E_c1_{\rm pass}(P-p_0)_+]$. The twelve openings are evaluations of $S_3$ at the L3 sum-check endpoint, which depends on the selected draw, so the pass event and $P$ stay in one expectation. Their deterministic cap 4,816,896 exceeds the whole slack and their uniform-digit mean is 1,384,320. Nothing here bounds them. The staged model does not compute them ([l4.md](../l4.md), section 4). The same structural question as in section 3.2 will arise: digits of a field element are uniform only if the element is.

**Images, not part of this task.** $M_T(t_0)=\mathbb E[1_R(1-q_3)(T-t_0)_+]$ with $T$ fixed before the L3 search. Section 1.3 shows that the allowance $t_0$ must be within about one percent of the measured 11.07 to 11.11 million. Twelve times the proved row 9 bound is 12,354,864 and leaves the planes no room. Because the allowed $M$ is below one energy unit, this also needs a tail bound, not a mean.

**The suffix.** Charged at its cap 43,008.

## 8. Paper library

Queries used generic terms only. None of the papers was read in full for this note.

* IACR search, "limited independence concentration sum of digits rejection sampling": 2022/1249, 2019/1011, 2024/2052, 2017/988. All treat one rejection step with a target law. Nothing on sums of digits.
* IACR search, "low digits of random subset sum equidistribution modulo power of two character sum": 2019/931, 2019/804, 2026/3055, 2011/567, 2007/066. Subset-sum algorithms with uniform coefficients. No character bound for a fixed coefficient vector.
* IACR search, "k-wise independence tail bound moment method sum of bounded variables": 2024/847, [2026/2304](https://eprint.iacr.org/2026/2304) (Gram moments and pairwise mixing of AES), 2016/565. The second sums squared overlaps of linked local responses to get pairwise statements. It is the nearest relative of the pair sum of section 4 and, like it, stops at pairs.
* IACR search, "challenge invertible modulo power of two cyclotomic ring uniform residues decomposition": [2019/1200](https://eprint.iacr.org/2019/1200), [2017/523](https://eprint.iacr.org/2017/523), already cited in [planes/README.md](../../planes/README.md). They concern invertibility modulo primes. Proposition 12 needs units modulo 32 only, which is the nilpotent-ideal argument of [witness/analysis.md](../../witness/analysis.md#excluding-specific-low-planes).
* IACR search, "second moment method pairwise independence Chebyshev completeness error folding norm check": [2026/721](https://eprint.iacr.org/2026/721), 2026/2304, 2026/269, 2026/3159, 2025/1495. No completeness argument from pair statistics.
* IACR search, "Krawtchouk polynomial bound fixed weight vector parity bias": 2026/2812, 2026/2417, 2023/1209, 2026/2357, [2026/3068](https://eprint.iacr.org/2026/3068) (parity leakage and sparse-mask sampling). The last title matches Lemma 7, item 2. Not read.
* Claim graph, five queries (concentration under limited independence, character sums of sparse ternary challenges modulo a power of two, low-order digit energy, almost $k$-wise independence tails, fixed-weight parity bias): titles only. Candidates: [2025/2282](https://eprint.iacr.org/2025/2282) (limited independence does not imply pseudorandomness), 2026/2357 (rare-event decorrelation for linear tests), [2026/2019](https://eprint.iacr.org/2026/2019) (the residue is the resource, challenge design in folding), 2026/622, 2023/1460.

Result: the library has no bound on the low digits of a sparse signed combination of a fixed integer array, and nothing that takes pairwise mixing to a tail bound. The limit found here, that pairwise control gives Chebyshev and no more, is the standard one.

## 9. Files and reproduction

| File | Content |
|---|---|
| [Charge.lean](Charge.lean), [Audit.lean](Audit.lean), [axioms.log](axioms.log), [check-lean.sh](check-lean.sh) | Eight lemmas: `chord`, `energyCharge`, `splitAllowance`, three hinges, `highPlane`, `highLinear`. Standard axioms only |
| [charge.py](charge.py), [charge.log](charge.log) | Section 1, exact rationals |
| [planes.cpp](planes.cpp) | Characters, Gram matrix, pair sum, sampler |
| [bound.py](bound.py), [bound.log](bound.log) | Exact $\mathbb EW$ and $\operatorname{Var}W$, assembly of Theorem 9, sample statistics |
| [structured.py](structured.py) | The structured inputs |
| [checks.py](checks.py), [checks.log](checks.log) | Exhaustive small-size checks of Lemma 4, the character formula, Fourier coefficients, lattice means, hinge constants |
| [certs/](certs) | The `.cert` output of planes.cpp for each input |
| [run.sh](run.sh) | Everything below |

```sh
A=/path/to/research/akita-completeness
mkdir work && cd work
python3 -B $A/reference/stage.py >stage.log && diff $A/reference/stage.log stage.log
sed '/^int main(/,$d' $A/reference/profiles.cpp >profiles.hpp
c++ -std=c++17 -O3 -I. -I$A/pivots $A/historymass/cases.cpp -o cases && ./cases
python3 -B $A/l4scope/planes/checks.py
sh $A/l4scope/planes/run.sh $A
MATHLIB_PACKAGES=/path/to/.lake/packages bash $A/l4scope/planes/check-lean.sh
```

The three `.bin` files matched their SHA-256 pins in [shifts/hashes.tsv](../../shifts/hashes.tsv). `run.sh` took 30 minutes on 30 cores. A second run reproduced the samples and Gram matrices byte for byte and the pair sums to 13 digits (their summation order depends on thread scheduling). The samples depend on the 16 fixed streams and not on the number of cores. The Gram and sample files (30 MB per input) are not archived.
