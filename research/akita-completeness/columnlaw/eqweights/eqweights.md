# The multiplier sum of the eq weights: a bound in expectation for full groups

**Historical calculation.** Theorem 1 assumes the eleven digits of a word lie in one group. The actual layout spreads them across eight groups. Use the [corrected block argument](../../sharedtail/block14.md) for the protocol. Lemmas 1 and 3 below are independent of that layout.

Labels: **Proof** means a written proof in this note. **Certificate** means exact computation by a script in this folder, with its log. **Toy check** means exhaustive enumeration at small parameters. **Experiment** means a sampling measurement. **Cited** means a textbook fact that I quote from memory; the paper library did not return it. **Conjecture** and **open** mean what they say. Nothing in this note is Lean-verified.

## Errors and gaps found

1. **The size estimate in [section 5.3 of point.md](../point/point.md#53-how-large-the-multiplier-is) is wrong by a factor near two in the exponent.** It takes 0.42 bits per digit variable, 4.6 bits per word. That figure is for one digit level with a phase while the other ten levels have phase zero. In a group, all eleven levels of a word carry phases, and the free frequency $k$ follows them. At full size the true multiplier of a word is at least $2^{-2.29}$ on average (**experiment**, [lower.log](lower.log)). So a full group has $\Gamma$ no smaller than about $2^{-679}$, not $2^{-1603}$, and a group needs about 620 digit variables, not 305, before the estimate falls below 1.
2. **The threshold of 1,024 digit variables in Conjecture E is too low.** With six active images in a row (1,056 digit variables, 96 words) the sum is at least $2^{-92}$ for typical points (**experiment** plus Jensen's inequality, [section 8](#8-what-is-false)). So $\Gamma^*\le2^{-200}$ fails there, and $\mathbb E\min(1,2^{41}\Gamma)\le2^{-80}$ fails there too.
3. **The "sufficient form" under Conjecture E is false** (**proof**, [section 8](#8-what-is-false)). Phases far from every multiple of $1/8$ do not bound a word's multiplier. If the phases of a word are aligned, $t_l=8^lt_0$, the multiplier is exactly 1 whatever $t_0$ is. There is an explicit point where every word of every row is aligned.
4. **Groups are not independent of each other.** A row holds 256 slots and a word takes 11, so one word per value of $i$ straddles each row boundary. The sum $\Gamma^*$ of point.md does not factor over groups. It is bounded by the product over groups after the straddling words are bounded by 1 ([section 7](#7-proof-of-theorem-1-and-several-groups)).
5. **The written full-group argument makes three corrections.** (a) The multiplier is a function of the nine differences $t_{l+1}-8t_l$, not of single phases, and the top digits need a decomposition of the word range ([Lemma 1](#2-the-word-multiplier)). (b) The zero count of step 3 holds with the explicit constant $110/Q$ and has an elementary proof; the usual Lang–Weil bound would only give order $Q^{-1/2}$ ([Lemma 3](#4-zeros-of-multilinear-polynomials)). (c) No event has to be removed in a full group; the reducible frequencies have total weight below $2^{-134}$ ([section 6](#6-reducible-frequencies)).
6. **The margin is about 0.22 bits.** The rounded-up bounds are $2^{-80.21}$ per group for $C=2^{41}$ and $2^{-67.68}$ across all 3,456 full groups. The term $110/Q$ dominates.
7. **Row 65 is not covered.** It is half full (2,048 digit variables per group). The majorant used here loses too much for it ([section 9](#9-what-this-gives-for-theorem-d)).
8. **The route reported in the [addendum of point.md](../point/point.md#10-addendum-19-december-2026-status-after-the-first-version) bounds a different sum.** The earlier calculation uses a factor $\Phi_l(k,t)$ in which one digit level has a phase and the others have none, and a group that reads each weight once. In the real layout the eleven levels of a word sit in one group at eleven consecutive weights. A product of such one-level factors is not an upper bound for $\max_k|\Phi_x|$: the aligned word of item 3 has multiplier 1 while each one-level factor is below 1. So its figures ($2^{-123.3}$, and a threshold of $2^{-200}$) do not carry over to $\Gamma$.

## Result in brief

For every group whose row is full (rows 66–92 for the identity root):
$$
 \mathbb E_\rho\,\Gamma_g(\rho)\;\le\;\frac{110}{Q}+2^{-130.7}\;\le\;2^{-121.21},\qquad
 \mathbb E_\rho\min\big(1,2^{41}\,\Gamma_g(\rho)\big)\le2^{-80.21}.
$$
This is [Theorem 1](#1-setting-and-statement). It is a **proof**, with the numbers by **certificate** ([fullsize.log](fullsize.log)), and it uses two **cited** facts of algebraic geometry in one step ([Lemma 5](#5-anticoncentration)). By Markov, $\Pr_\rho[\Gamma_g>2^{-21}]\le2^{-100.2}$. Conjecture E asks for $2^{-200}$ in place of $2^{-21}$; a bound on the mean of this size cannot give that, and I did not prove it.

## 1. Setting and statement

$q=2^{32}-99$, $K=\mathbb F_{q^4}$, $Q=q^4$, $\tau:K\to\mathbb F_q$ nonzero and $\mathbb F_q$-linear, $\psi(x)=e^{2\pi ix/q}$, $e(\theta)=e^{2\pi i\theta}$.

**Weights.** A group is a pair $g=(r,j)$: an S1 row $r$ and a position block $j<128$. Its slots are the pairs $(h,i)$, $h<256$, $i<16$. Write $S\subseteq\{1,\dots,12\}$ for the bits of $(h,i)$ and $x=(x_1,\dots,x_{12})$ for the twelve coordinates of the L1 point that enter ([nextPartials](../../moving/points.hpp#L87), **code**). The weight of a slot is
$$
 \beta_S(x)=\prod_{m\in S}x_m\prod_{m\notin S}(1-x_m).
$$
For a table $\lambda:\{0,1\}^{12}\to\mathbb F_q$ the sum $\sum_S\lambda(S)\beta_S(x)$ is its multilinear extension $P_\lambda(x)$. The substitution $r_m=x_m/(1-x_m)$ is not needed.

**Words.** A word is a field word $u\in\mathbb F_q$ of an active T0 image, taken in the centred range $|u|\le(q-1)/2$ with eleven balanced base-8 digits $d_l(u)\in[-4,3]$, $u=\sum_ld_l8^l$ ([digits](../../law/prefix.hpp#L11), **code**). Digit level $l$ of coefficient $16j+i$ of image $b$ sits in row $\lfloor n/256\rfloor$ at slot $(n\bmod256,\,i)$, $n=16768+11b+l$ ([history.hpp](../../moving/history.hpp#L122), **code**). So a word occupies eleven consecutive values of $h$ at one value of $i$. A word is **full in $g$** if all eleven lie in row $r$. A group is **full** if every one of its 4,096 slots holds a digit of an active image. A full group has 22 or 23 full words for each $i$, so 352 or 368 in all.

**Multiplier.** For $a\in K$ and a word $x$ that is full in $g$, with slots $S_x(0),\dots,S_x(10)$,
$$
 \Phi_x(a,k)=\mathbb E_u\,\psi\Big(ku+\sum_{l<11}d_l(u)\,t_{x,l}(a)\Big),\qquad t_{x,l}(a)=\tau\big(a\,\beta_{S_x(l)}(\rho)\big),
$$
$$
 \Gamma_g(\rho)=\sum_{a\in K\setminus0}\ \prod_{x\text{ full in }g}\ \max_{k\in\mathbb F_q}|\Phi_x(a,k)| .
$$
Words that straddle a row are left out of the product. Each factor is at most 1, so $\Gamma_g$ is at least the sum that keeps them.

**Theorem 1 (proof; numbers by certificate; Lemma 5 uses two cited facts).** For every full group $g$,
$$
 \mathbb E_\rho\,\Gamma_g(\rho)\;\le\;\frac{110}{Q}+(Q-1)\,W(0)+12\,W(\mathrm{Red})\;\le\;2^{-121.21},
$$
where $(Q-1)W(0)\le2^{-168.2}$ and $12\,W(\mathrm{Red})\le2^{-130.7}$ are defined in sections 3 and 6. Consequently $\mathbb E_\rho\min(1,2^{41}\Gamma_g)\le2^{-80.21}$.

The proof has four parts: a majorant for one word (section 2), the Poisson identity (section 3), a zero count for multilinear polynomials (section 4), and a bound for the weight of the reducible ones (sections 5 and 6).

## 2. The word multiplier

Let $D(\theta)=\big|\tfrac18\sum_{d=-4}^{3}e(d\theta)\big|=\big|\sin8\pi\theta/(8\sin\pi\theta)\big|$ and
$$
 G(\sigma)=1-\tfrac{7}{54}\sin^2(\pi\sigma)=\tfrac{101}{108}+\tfrac{7}{108}\cos(2\pi\sigma).
$$

**Lemma 1 (proof).** Let $t_0,\dots,t_{10}\in\mathbb F_q$ and $s_l=t_{l+1}-8t_l$. Then for every $k$
$$
 \Big|\mathbb E_u\,\psi\Big(ku+\sum_ld_l(u)t_l\Big)\Big|\;\le\;\sum_{L=0}^{10}p_L\prod_{l=0}^{L-2}G(s_l/q),
$$
where $p_L=n_L8^L/q$, $\sum_Lp_L=1$, and $n_L$ is the number of blocks of size $8^L$ in the decomposition below: $(n_0,\dots,n_{10})=(5,11,5,7,7,7,7,7,7,7,3)$ (**certificate**). In particular $p_{10}=0.7500$, $p_9=0.2188$, $p_8=0.0273$. An empty product is 1.

*Proof.* **Step 1, blocks.** Call a block of level $L$ a set of integers whose digits at levels $\ge L$ are fixed and whose lower $L$ digits are free. It is an interval of $8^L$ integers, and blocks are nested. The centred range is an interval, so it is a disjoint union of maximal blocks; let $n_L$ be the number of level $L$. Put $\varphi_l=(k8^l+t_l)/q$. The phase of $u$ is $\sum_ld_l(u)\varphi_l$ modulo 1, because $u=\sum_ld_l8^l$. On a block of level $L$ the sum factors, and its modulus is $8^L\prod_{l<L}D(\varphi_l)$. Hence the left side is at most $\sum_Lp_L\prod_{l<L}D(\varphi_l)$. Note $\varphi_{l+1}-8\varphi_l=s_l/q$ for every $k$: the free frequency moves all phases along one line and leaves the differences fixed.

**Step 2, factorisation.** Let $M_0$ be the set of $\theta$ within $1/8$ of an integer. Put $U=D^{8/9}$ and $V=D^{1/9}$ on $M_0$, and $U=V=D^{1/2}$ outside. Then $UV=D$ and $D\le U,V\le1$, so
$$
 \prod_{l<L}D(\varphi_l)\;\le\;\prod_{l=0}^{L-2}U(\varphi_l)\,V(\varphi_{l+1}),
$$
since the right side equals $U(\varphi_0)V(\varphi_{L-1})\prod_{0<l<L-1}D(\varphi_l)$.

**Step 3, the kernel inequality.** For all real $\varphi,\varphi'$: $U(\varphi)V(\varphi')\le G(\varphi'-8\varphi)$.

*Case A, both in $M_0$.* Reduce both to $[-\tfrac18,\tfrac18]$; this changes $\varphi'-8\varphi$ by an integer. For $|\theta|<\tfrac18$, the product formula of the sine gives $\log\frac{\sin y}{y}=-\sum_{n\ge1}\zeta(2n)y^{2n}/(n\pi^{2n})$, so
$$
 \log D(\theta)=-\sum_{n\ge1}\frac{\zeta(2n)}{n}(8^{2n}-1)\theta^{2n}\le-\frac{21\pi^2}{2}\theta^2 .
$$
With $s=\varphi'-8\varphi$, Cauchy–Schwarz gives $s^2\le81\big(\tfrac19\varphi'^2+\tfrac89\varphi^2\big)$. So $U(\varphi)V(\varphi')\le\exp(-as^2)$ with $a=7\pi^2/54=1.279$. If $|s|\le\tfrac12$: the inequalities $e^{-y}\le1-y+y^2/2$ for $y\ge0$ and $\sin^2y\le y^2-y^4/3+2y^6/45$ reduce the claim $e^{-as^2}\le1-\tfrac{a}{\pi^2}\sin^2\pi s$ to $\tfrac a2+\tfrac{2\pi^4}{45}s^2\le\tfrac{\pi^2}{3}$, which holds since the left side is at most $0.64+1.09$ and the right side is $3.28$. If $\tfrac12<|s|\le\tfrac98$: $e^{-a/4}=0.727\le\tfrac{47}{54}=\min G$.

*Case B, one of them outside $M_0$.* There $D\le1/(8\sin\tfrac\pi8)=0.327$, so that factor is at most $0.572$, the other is at most 1, and $0.572\le\tfrac{47}{54}$.

Steps 1–3 give the lemma. Level 10 is never used, so a product has at most nine factors. ∎

**Remarks.**

* *Two adjacent levels* (the question of step 1 of the route). $\max_\theta D(\theta)D(8\theta+\sigma)\le1-\tfrac7{54}\sin^2\pi\sigma$ (**proof**: Step 3). On a grid the maximum is 1 at $\sigma=0$, $0.647$ at $\sigma=\tfrac12$, and has mean $0.876$ ([kernel.log](kernel.log), **toy check**). It is below 1 unless $\sigma$ is an integer, for every $k$.
* *The constant $7/54$ cannot be improved in this form* (**proof sketch**). A function with nonnegative Fourier coefficients and value 1 at 0 has curvature at least $2\pi^2(1-\widehat G(0))$ at 0. Near aligned phases the true multiplier of a long word is $1-\tfrac{21\pi^2}{2}\min_{\varphi_0}\sum_l\varphi_l^2$, and the map from the phases to the differences has largest singular value close to 9. So a product $\prod_lG(s_l)$ above it needs $\widehat G(0)\ge1-\tfrac{21}{4\cdot81}=\tfrac{101}{108}$, up to the boundary effect of a word of ten levels.
* *Top digits.* $q$ is close to $8^{11}/2$. Three blocks of level 10 cover three quarters of the range. The rest is covered by blocks of lower level, for which fewer differences are available.

**Toy check** ([kernel.log](kernel.log)). The kernel inequality on a grid of $32768\times4096$ points and on two million points near the tangency: largest ratio 1.000000000000, at the origin. Lemma 1 against an exact Fourier transform: for $p=251$ with three digits, all 63,001 pairs of differences; for $p=2039$ with four digits, 20,000 random phase vectors, largest ratio 0.996. At full size, the block formula of Step 1 agrees with a direct sum over all $q$ words to nine digits, and Lemma 1 holds on 1,000 sampled words with largest ratio 0.85 ([lower.log](lower.log), **experiment**).

## 3. The Poisson identity

Fix a full group. For a full word $x$ and $l\le8$ let $c_{x,l}$ be the table that is $1$ at $S_x(l+1)$, $-8$ at $S_x(l)$ and zero elsewhere, so that $s_{x,l}(a)=\tau\big(a\,P_{c_{x,l}}(\rho)\big)$. Define the word majorant
$$
 G_x(a)=\sum_Lp_L\prod_{l=0}^{L-2}G\big(s_{x,l}(a)/q\big).
$$
By Lemma 1, $\max_k|\Phi_x(a,k)|\le G_x(a)$.

**Fourier side.** $G(s/q)=\sum_{\nu\in\{-1,0,1\}}\widehat g(\nu)\psi(\nu s)$ with $\widehat g(0)=w_0=\tfrac{101}{108}$ and $\widehat g(\pm1)=\tfrac7{216}$. So $G_x(a)=\sum_{\nu\in\{-1,0,1\}^9}W_x(\nu)\,\psi\big(\sum_l\nu_ls_{x,l}(a)\big)$, where $W_x$ is a probability measure: with probability $\pi_J$ the first $J$ coordinates are independent with law $\widehat g$ and the others are zero, $\pi_9=p_{10}$, $\pi_J=p_{J+1}$ for $1\le J\le8$, $\pi_0=p_0+p_1$. Let $W=\bigotimes_xW_x$ on $\{-1,0,1\}^n$, $n=9\cdot\#\{\text{full words}\}$ (3,168 or 3,312). For $\nu$ in its support let $\lambda_\nu=\sum_{x,l}\nu_{x,l}c_{x,l}$ and $P_\nu=P_{\lambda_\nu}$. On the slots of a word, $\lambda_\nu$ takes the values
$$
 \lambda_\nu(S_x(l))=\nu_{x,l-1}-8\nu_{x,l}\quad(0\le l\le9,\ \nu_{x,-1}=\nu_{x,9}=0),
$$
and it is zero on the level-10 slots and on the slots of straddling words. The map $\nu\mapsto\lambda_\nu$ is injective, and the values lie in $\{0,\pm1,\pm7,\pm8,\pm9\}$.

**Lemma 2 (proof).** For every point $\rho$,
$$
 \Gamma_g(\rho)\le\Gamma_G(\rho):=\sum_{a\ne0}\prod_xG_x(a)=Q\cdot W\{\nu:P_\nu(\rho)=0\}-1 ,
$$
and
$$
 \mathbb E_\rho\,\Gamma_G=(Q-1)\,W(0)+\sum_{\nu\ne0}W(\nu)\big(Q\Pr_\rho[P_\nu(\rho)=0]-1\big).
$$
*Proof.* $\prod_xG_x(a)=\sum_\nu W(\nu)\psi\big(\tau(aP_\nu(\rho))\big)$. For $y\in K$, $\sum_{a\in K}\psi(\tau(ay))$ is $Q$ if $y=0$ and $0$ otherwise, because $a\mapsto\tau(ay)$ is onto $\mathbb F_q$ when $y\ne0$. The term $a=0$ is $\prod_xG_x(0)=1$. Take the expectation; $P_0=0$. ∎

This is the identity of step 2 of the route. It is exact. The word majorant is a mixture and not a pure product, which changes nothing in the identity.

**Certificate.** $W_x(0)=\sum_J\pi_Jw_0^J=0.558057=2^{-0.8415}$, so $(Q-1)W(0)\le2^{128-0.8415\cdot352}=2^{-168.2}$ ([fullsize.log](fullsize.log)).

**Toy check** ([poisson.log](poisson.log)). For $p\in\{3,5,7\}$, extension degree 1 and 2, two to four variables, three to five forms and random functions with nonnegative Fourier coefficients, the identity is checked at every point of $K^m$ (up to 6,561 points), and the averaged identity is checked against exact zero counts, for products and for a mixture. All errors are below $10^{-13}$.

## 4. Zeros of multilinear polynomials

**Lemma 2a (proof).** Let $\mathcal F$ be a finite family of multilinear polynomials in $m$ variables over $K$, not all zero, with no common nonconstant factor. Then $\Pr_{z\in K^m}[f(z)=0\ \forall f\in\mathcal F]\le m(m-1)/Q^2$.

*Proof.* Induction on $m$. For $m=0$ the family contains a nonzero constant. Let $m\ge1$ and write each $f=f^0+yf^1$ in the last variable. If every $f^1$ is zero, apply the case $m-1$. Otherwise let $\mathcal F'$ be the family of all $f^0$ and $f^1$; it has no common factor, since such a factor would divide every $f$. Fix $z\in K^{m-1}$. If all of $\mathcal F'$ vanishes at $z$, every $y$ is a common zero. If not, the common zeros in $y$ are the solutions of $v^0+yv^1=0$ for the vectors $v^e=(f^e(z))_f$, not both zero; there is at most one, and only if all minors $R_{f,h}=f^0h^1-f^1h^0$ vanish at $z$. So
$$
 \Pr[\mathcal F=0]\le\Pr[\mathcal F'=0]+\tfrac1Q\Pr_z[R_{f,h}(z)=0\ \forall f,h].
$$
Some $R_{f,h}$ is not the zero polynomial. Suppose all were. Pick $h$ with $h^1\ne0$ and write $h^0/h^1=p/r$ in lowest terms. Then $f^0r=f^1p$ for every $f$, so $r$ divides $f^1$, $f^1=r\,e_f$, $f^0=p\,e_f$, and $p+yr$ is a nonconstant common factor: a contradiction. A nonzero $R_{f,h}$ has degree at most 2 in each of $m-1$ variables, so it vanishes with probability at most $2(m-1)/Q$. With the induction hypothesis, $(m-1)(m-2)/Q^2+2(m-1)/Q^2=m(m-1)/Q^2$. ∎

**Lemma 3 (proof).** Let $P$ be an irreducible multilinear polynomial over $K$ that depends on exactly $m'\ge1$ variables. Then
$$
 -\frac{m'-1}{Q}\;\le\;Q\Pr[P=0]-1\;\le\;\frac{(m'-1)(m'-2)}{Q}.
$$
For twelve variables the right side is at most $110/Q$. If $P\ne0$ has $k$ irreducible factors, then $Q\Pr[P=0]-1\le k(1+110/Q)-1<12$. If $P$ is a nonzero constant, $Q\Pr[P=0]-1=-1$.

*Proof.* Write $P=B+yA$ in a variable it depends on, $A\ne0$. For fixed values of the other variables there is one zero in $y$ if $A\ne0$, $Q$ zeros if $A=B=0$, and none otherwise. So $\Pr[P=0]=\tfrac1Q(1-\Pr[A=0])+\Pr[A=B=0]$. A common factor of $A$ and $B$ would be a proper factor of $P$, so Lemma 2a applies in $m'-1$ variables, and $\Pr[A=0]\le(m'-1)/Q$ by Schwartz–Zippel. For a product, add the factors; a multilinear polynomial in twelve variables has at most twelve. ∎

**Remarks.** The factors of a multilinear polynomial are multilinear in disjoint sets of variables. So $P_\lambda$ is reducible exactly when, for some split of the variables into two nonempty sets $A$ and $B$, the table $\lambda$ read as a $2^{|A|}\times2^{|B|}$ matrix has rank 1 with both factors nonconstant. Rank does not depend on the field, so reducibility over $K$ and over $\mathbb F_q$ agree. The classical bound for a hypersurface of degree $d$ is $|Q\Pr-1|\lesssim d^2Q^{-1/2}$; the bound here is of order $1/Q$ and uses only multilinearity.

**Toy check** ([zeros.log](zeros.log)). Every table over $\mathbb F_p$ is enumerated, factored and its zeros counted over $K$: $(p,d,m)$ = (3,1,2), (5,1,2), (3,2,2), (7,2,2), (2,2,3), (2,3,3), (3,1,3), (3,2,3), (5,1,3), (2,2,4), (2,3,4), up to 390,625 tables. Lemma 3 holds for every one. The extreme values of $Q(Q\Pr-1)$ for irreducible $P$ are $[-1,0]$ in two variables (allowed $[-1,0]$), $[-1.89,1.33]$ in three (allowed $[-2,2]$) and $[-2.64,4.13]$ in four (allowed $[-3,6]$). Lemma 2a is checked on all coprime pairs for five parameter sets; in two variables the bound $2/Q^2$ is attained.

## 5. Anticoncentration

A frequency vector with a reducible $P_\nu$ is rare under $W$ because $W$ is spread: every coordinate has an atom of at most about 0.95.

**Conditional atoms (certificate).** Order the coordinates word after word and, inside a word, by $l$. Let $\theta_{x,l}$ be the largest value of $\Pr[\nu_{x,l}=v\mid\text{all later coordinates}]$ over $v$ and over the conditioning. Words are independent, and inside a word the worst case is that all later coordinates are zero, where
$$
 \theta_l=\frac{A_l+w_0B_l}{A_l+B_l},\qquad A_l=\sum_{J\le l}\pi_J,\quad B_l=\sum_{J>l}\pi_Jw_0^{J-l-1}.
$$
(If a later coordinate is nonzero, the coordinate has law $\widehat g$ and its largest atom is $w_0\le\theta_l$.) Values: $\theta_0,\dots,\theta_4=0.93519$, $\theta_5=0.93522$, $\theta_6=0.93547$, $\theta_7=0.93731$, $\theta_8=0.95139$ ([fullsize.log](fullsize.log)). For $r\le n$ let $\Theta(r)$ be the product of the $r$ largest of the $n$ atoms.

**Lemma 4 (proof).** If $X\subseteq\mathbb F_q^n$ is an affine subspace of dimension $D$, then $W(X)\le\Theta(n-D)$.

**Lemma 5 (proof from two cited facts).** Let $X\subseteq\overline{\mathbb F}_q^{\,n}$ be a closed algebraic set whose irreducible components have dimension at most $D$ and degrees that sum to $\delta$. Then $W(X\cap\mathbb F_q^n)\le\delta\,\Theta(n-D)$.

*Proof.* It suffices to treat an irreducible $X$ of dimension $d$ and degree $\delta$, with the bound $\delta\max_{|F|=n-d}\prod_{i\in F}\theta_i$, by induction on $n$. Slice by the last coordinate: $W(X)=\sum_c\Pr[\nu_n=c]\,W_c(X_c)$, where $W_c$ is the conditional law of the first $n-1$ coordinates and $X_c=X\cap\{\nu_n=c\}$. The measure $W_c$ has the same conditional atoms. If $X$ lies in one hyperplane $\{\nu_n=c_0\}$, then $W(X)\le\theta_n\,W_{c_0}(X)$ and $X$ has the same dimension and degree in $n-1$ coordinates; the set $F$ gains the index $n$. Otherwise every nonempty slice has all components of dimension $d-1$ (Krull) with degrees summing to at most $\delta$ (**cited**: the Bézout inequality for a hyperplane section; Heintz 1983, or Hartshorne, Theorem I.7.7), so the induction hypothesis gives each slice the same bound with a set $F$ of size $(n-1)-(d-1)$, and the weights $\Pr[\nu_n=c]$ sum to 1. For $n=0$ the bound is $\delta\ge1$. ∎

Lemma 4 is the case $\delta=1$, where the cited fact is trivial.

**Toy check** ([anti.log](anti.log)). The mass of the matrices of rank at most 1 under random product measures and under a mixture, for $2\times2$ up to $3\times3$ matrices over $\mathbb F_3$ and $\mathbb F_5$, read through injective linear maps, always lies below the bound. The bound is loose at this size, so this is a consistency check only.

## 6. Reducible frequencies

Let $\mathrm{Red}$ be the set of $\nu$ in the support of $W$ such that, for some split of the twelve variables into nonempty sets $A$ and $B$, the table $\lambda_\nu$ has rank at most 1 as a $2^{|A|}\times2^{|B|}$ matrix. It contains every $\nu$ with reducible $P_\nu$ (and $\nu=0$). There are 2,047 splits. Write $a=\min(|A|,|B|)$.

**6.1 One of the four $i$-variables against the rest (proof).** The two halves of the table are the tables of the words with that bit of $i$ equal to 0 and to 1; the layout in $h$ does not depend on $i$. Rank at most 1 means that one half is $c$ times the other, or the first half is zero. By injectivity, $\nu_{x'}=c\,\nu_x$ for each pair of partner words. The coordinates lie in $\{-1,0,1\}$, so $c\in\{0,1,-1\}$ or the first half is zero: four subspaces of dimension $n/2$. By Lemma 4 the weight is at most $4\,\Theta(n/2)$ for each of the four variables.

**6.2 One of the eight $h$-variables against the rest (proof and certificate).** The two halves are the slots with bit $t$ of $h$ equal to 0 and to 1. Rank at most 1 means the lower half is zero, or the upper half is $c$ times the lower one with $c$ a ratio of two table values. The values lie in $\{0,\pm1,\pm7,\pm8,\pm9\}$, so $c$ is one of 27 ratios, and with the first case there are 28 subspaces $V_c$. The condition does not mix values of $i$, so $\dim V_c$ is 16 times the dimension for one value of $i$, and that is 198 or 207 minus the rank over $\mathbb F_q$ of a system of 128 equations with small integer entries. The script computes these ranks by exact elimination modulo $q$ for all 27 rows, 8 bits and 28 ratios. The largest $\dim V_c$ in each row is between 1,584 and 1,680 ([fullsize.log](fullsize.log)), close to $n/2$. By Lemma 4 the weight is at most $28\,\Theta(n-\max_c\dim V_c)$.

**6.3 Splits with $a\ge2$ (proof from Lemma 5 and one more cited fact).** The matrices of rank at most 1 of size $2^a\times2^b$ form an irreducible cone of dimension $2^a+2^b-1$ and degree $\binom{2^a+2^b-2}{2^a-1}$ (**cited**: the Segre variety; Harris, *Algebraic Geometry*, Example 18.15). The frequency vectors with such a table form its intersection with a linear space of dimension $n$, so by the Bézout inequality the components have dimension at most $2^a+2^b-1$ and total degree at most that binomial. Lemma 5 gives weight at most $\binom{2^a+2^b-2}{2^a-1}\Theta(n-2^a-2^b+1)$ for each split. For $a=2$ the dimension is 1,027 of 3,168 and the degree is $2^{27.4}$; for $a=6$ they are 127 and $2^{122.6}$.

**Total (certificate).** Summing 6.1–6.3 over all splits, $12\,W(\mathrm{Red})\le2^{-130.7}$ in the worst rows (66, 77, 88) and $\le2^{-139.5}$ in the best ([fullsize.log](fullsize.log)). The splits of 6.2 dominate.

The reducible frequencies stand for real rare events. For example, the tables with a zero half belong to the event $x_m\in\{0,1\}$, and the ratio $c=8$ for the lowest bit of $h$ belongs to the event $x_m=\tfrac89$, where $\beta_{h+1}=8\beta_h$ for even $h$. In a full group none of these events makes $\Gamma_G$ large by itself, and the weights above show it: no event needs to be removed.

## 7. Proof of Theorem 1, and several groups

*Proof of Theorem 1.* By Lemma 2, $\mathbb E\,\Gamma_g\le(Q-1)W(0)+\sum_{\nu\ne0}W(\nu)(Q\Pr[P_\nu=0]-1)$. No $P_\nu$ with $\nu\ne0$ is the zero polynomial, by injectivity. By Lemma 3 a term is negative if $P_\nu$ is constant, at most $W(\nu)\cdot110/Q$ if $P_\nu$ is irreducible, and at most $12\,W(\nu)$ otherwise, in which case $\nu\in\mathrm{Red}$. The weights sum to 1. So
$$
 \mathbb E\,\Gamma_g\le(Q-1)W(0)+\frac{110}{Q}+12\,W(\mathrm{Red})\le\frac{110}{Q}+2^{-130.7}\le2^{-121.21}.\qquad∎
$$

In [fullsize.py](fullsize.py), each power in the products rounds up to a multiple of $2^{-384}$. Rational comparisons after raising both sides to the 10th or 100th power check the bounds. The table displays approximate base-two exponents. Its rounded values serve only for comparison.

| Row type | Full words | $n$ | $(Q-1)W(0)$ | $12\,W(\mathrm{Red})$ | $110/Q$ | Total | Times $2^{41}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| worst (rows 66, 77, 88) | 352 | 3,168 | $2^{-168.2}$ | $2^{-130.8}$ | $2^{-121.219}$ | $2^{-121.2167}$ | $2^{-80.2167}$ |
| best (rows 74, 85) | 368 | 3,312 | $2^{-181.7}$ | $2^{-139.6}$ | $2^{-121.219}$ | $2^{-121.2186}$ | $2^{-80.2186}$ |

**Where the bound is tight and where it is not.** The term $110/Q$ is the whole bound. It is the worst case of Lemma 3 applied to every irreducible $P_\nu$ with no cancellation. For a typical $P_\nu$ the two terms $Q\Pr[A=B=0]$ and $\Pr[A=0]$ of the proof both equal $1/Q$ to first order and cancel, so the true mean is probably far below $1/Q$ (**conjecture**). Showing it needs a second-order count for the resultant hypersurface of Lemma 2a, which has degree 2 in each variable; I do not have an elementary proof.

**Several groups (proof).** Let $\Gamma^*$ be the sum of point.md over $a\in K^{\mathcal G}$ for a set $\mathcal G$ of groups. A word that is full in $g$ depends on $a_g$ only. Bound every other word by 1. Then
$$
 \Gamma^*\le\prod_{g\in\mathcal G}(1+\Gamma_g)-1,\qquad\min(1,C\,\Gamma^*)\le(e-1)\,C\sum_g\Gamma_g\quad(C\ge1),
$$
the second because $e^y-1\le(e-1)y$ for $y\le1$. For the 3,456 full groups of the identity root (rows 66–92, 128 blocks each) and $C=2^{41}$: $\mathbb E_\rho\min(1,2^{41}\Gamma^*_{66..92})\le2^{-67.68}$. The computation bounds $e-1$ by $\sum_{k=1}^7 1/k!+9/(8\cdot8!)$, using a geometric tail from $k=8$.

## 8. What is false

**The single-phase criterion (proof).** If $t_l=8^lt_0$ for all $l$, then $\sum_ld_l(u)t_l=t_0u$ and $|\Phi(a,-t_0)|=1$, for any $t_0$. So no condition on the positions of single phases bounds a word. The eq weights realise this: at the point with $x_m=r_m/(1+r_m)$, $r_m=8^{2^m}$ for the eight variables of $h$ (bit $m$ of $h$), one has $\beta_{h,i}=8^h\beta_{0,i}$ for all $h$. There every full word of every row is aligned for every $a$, so $\Gamma_g=Q-1$ for every group. This point has probability $Q^{-8}$. A random word there has multiplier 1.000000000000 while six of its eleven phases lie further than $1/32$ from every multiple of $1/8$ ([lower.log](lower.log); the identity $\beta_h=8^h\beta_0$ is checked in $\mathbb F_q$, **certificate**).

**The size of the multiplier (experiment).** At full size, with $K=\mathbb F_q[X]/(X^4-2)$, four random points, random $a$ and random full words, the exact multiplier at the best of a few frequencies has mean $\log_2$ equal to $-2.29$ (standard error 0.02, 1,000 samples, [lower.log](lower.log)). This is a lower bound for the mean of $\log_2\max_k|\Phi|$. The toy field $p=2039$ with four digits shows the same effect: $-0.82$ per word against $-1.91$ from four independent levels ([kernel.log](kernel.log), **toy check**).

**The threshold (experiment plus proof).** By Jensen's inequality, for every $\rho$,
$$
 \Gamma_g(\rho)\ge(Q-1)\exp\Big(\operatorname*{mean}_{a\ne0}\sum_x\ln\max_k|\Phi_x(a,k)|\Big).
$$
With the measured mean, a group with $w$ full words has $\Gamma_g\ge2^{128-2.29w}$ at typical points:

| Active images in the row | Words | Digit variables | $\Gamma_g$ is at least | This note proves at most |
|---:|---:|---:|---:|---:|
| 6 | 96 | 1,056 | $2^{-92}$ | nothing |
| 8 | 128 | 1,408 | $2^{-165}$ | nothing |
| 11 | 176 | 1,936 | $2^{-275}$ | nothing |
| 19 | 304 | 3,344 | $2^{-568}$ | main term $2^{-128}$ only |
| 22 or 23 (full) | 352 or 368 | 4,096 | $2^{-679}$ | $2^{-121.2}$ on average |

So a group with 1,056 digit variables violates both $\Gamma^*\le2^{-200}$ and $\mathbb E\min(1,2^{41}\Gamma)\le2^{-80}$. By this measurement at least 7 active images are needed for $2^{41}\Gamma\le2^{-80}$ and at least 9 for $\Gamma\le2^{-200}$. The method of this note needs 19 for its main term and was only carried out for full rows.

## 9. What this gives for Theorem D

Theorem D of point.md bounds the error by $\|h\|_\infty\,\Gamma^*(\rho)\,\|\widehat f\|_1$ at each point, with $\|\widehat f\|_1<2^{41}$ for a moment of degree four.

* **If the leak contains full rows only** (for the identity root: the $E_1$ values of rows 66–92), the error averaged over the L1 point is at most $\|h\|_\infty\cdot2^{-67.68}$ for every moment of degree four of the block-14 cells, jointly with any bounded function of that part of the source (**proof**, Theorem 1 and section 7). For one group alone it is $2^{-80.2}$.
* **Row 65 of the identity root is not covered.** Its 128 groups read 2,048 digit variables: 176 full words and 16 words cut after seven levels. The main term of this note is then $(Q-1)\cdot0.558^{176}\approx2^{-20}$, which is useless. The truth is probably fine: the experiment allows a value as small as $2^{-275}$. Covering it needs a majorant with Fourier mass at zero below $0.37$ per word; the product form used here cannot go below $0.558$ (remark in section 2). This is **open**. Also, all weights of row 65 share the factor $x_m$ of the top bit of $h$, so at $x_m=0$ every weight vanishes and $\Gamma=Q-1$: the mean of $\min(1,C\Gamma)$ is at least $2^{-128}$ there, and a bound on the mean of $\Gamma$ itself needs that event removed first.
* **The way around that point.md already names** is to reveal the words of the thin groups, here images 0–11. They then stop being hash entropy. For the identity root these are setup rows 0–11, so Theorem D would say nothing about cells taken from those rows. Whether that is acceptable is a decision for the owner of point.md; I did not check it against the column charge.
* **Roots other than the identity.** Theorem 1 is proved for full rows. A row with missing images needs at least 19 active images for the main term and a new run of the rank computation of 6.2 for its pattern. Not done.
* **Conjecture E as stated is not proved, and its threshold is false.** What replaces it for full groups is a bound on the mean, $2^{-121.2}$ per group. A bound of the form "$\Gamma^*\le2^{-200}$ outside a set of probability $2^{-100}$" would need a second moment or the cancellation described in section 7.

## 10. What the paper library returned

IACR library (28,217 papers) and the claim graph, generic terms only. Queries: number of zeros of a multilinear polynomial over a finite field; point count of a hypersurface, Lang–Weil explicit; Schwartz–Zippel for varieties, for product measures, anticoncentration on an algebraic variety; degree bound for the points of an algebraic set, Bézout; positive-definite majorant, Beurling–Selberg, nonnegative Fourier coefficients; exponential sums over digits, sum-of-digits function, digit expansion modulo a prime; leftover hashing by Fourier analysis for linear forms; distribution of a combination of eq weights at a random point.

* **Point counts of multilinear hypersurfaces.** Nothing. Returned and not relevant: [Multilinear Schwartz–Zippel mod N](https://eprint.iacr.org/2022/458) (composite moduli, not extension fields; title and claim read), [A Note on Efficient Computation of the Multilinear Extension](https://eprint.iacr.org/2024/1103) (abstract read: evaluation cost), [Fast Enumeration Algorithm for Multivariate Polynomials](https://eprint.iacr.org/2023/619), [Adaptive Special Soundness](https://eprint.iacr.org/2024/2038) (generalises multilinear composite Schwartz–Zippel lemmas). Lemmas 2a and 3 are proved here from scratch.
* **Positive-definite majorants.** Nothing. Returned and not relevant: [On a Conjecture of O'Donnell](https://eprint.iacr.org/2020/002), [Finding Significant Fourier Coefficients](https://eprint.iacr.org/2016/682), [On Exponential Sums, Newton identities and Dickson Polynomials](https://eprint.iacr.org/2010/039). The majorant $G$ is built here.
* **Digit expansions.** Nothing on characters of digits of a uniform residue. Returned and not relevant: papers on $\tau$-adic and signed digit sets for scalar multiplication ([2008/153](https://eprint.iacr.org/2008/153), [2013/705](https://eprint.iacr.org/2013/705)), [Exponential sums in linear cryptanalysis](https://eprint.iacr.org/2024/1755).
* **Degree bounds for varieties.** Only uses of Bézout bounds in algebraic cryptanalysis ([2024/250](https://eprint.iacr.org/2024/250), [2026/1969](https://eprint.iacr.org/2026/1969)). No statement of the Bézout inequality or of the degree of the Segre variety.

**Facts cited from memory and not checked against a source in the library.** (1) The Bézout inequality: a hyperplane section, or a linear section, of a closed set has components whose degrees sum to at most the degree of the set (Heintz, *Definability and fast quantifier elimination in algebraically closed fields*, 1983; Hartshorne, Theorem I.7.7 for the projective case). (2) The matrices of rank at most 1 of size $u\times v$ form an irreducible cone of dimension $u+v-1$ and degree $\binom{u+v-2}{u-1}$ (Harris, *Algebraic Geometry: A First Course*, Example 18.15). They enter only through Lemma 5 in section 6.3. Sections 6.1 and 6.2 do not use them. (3) $X^4-c$ is irreducible over $\mathbb F_q$ when $c$ and $-4c$ are non-squares (Lidl–Niederreiter, Theorem 3.75); used only to build a model of $K$ in the experiment. Please check the three references before relying on them.

## 11. Reproduction

Any interpreter with numpy. From this folder:

```sh
python kernel.py   > kernel.log     # Lemma 1: kernel inequality, small primes, aligned phases
python poisson.py  > poisson.log    # Lemma 2: Poisson identity at every point, small parameters
python zeros.py    > zeros.log      # Lemmas 2a and 3: every multilinear polynomial, small parameters (about 1 minute)
python anti.py     > anti.log       # Lemma 5: small consistency check
python fullsize.py > fullsize.log   # all full-size numbers and the rank certificate of section 6.2
python lower.py    > lower.log      # full-size experiment and the aligned point (about 2 minutes)
```

[gf.py](gf.py) holds the small fields used by the checks. Scripts: [kernel.py](kernel.py), [poisson.py](poisson.py), [zeros.py](zeros.py), [anti.py](anti.py), [fullsize.py](fullsize.py), [lower.py](lower.py).
