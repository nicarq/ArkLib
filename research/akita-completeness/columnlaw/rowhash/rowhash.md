# Hashing with a revealed setup row: T2 images of blocks 23–28 in rows 4–9

The [review](review.md) lists qualifications to the conditioning and examples in sections 3 and 5. Read those examples as sketches.

Private research note, 19 December 2026. Scope: the [direct 30-variable fp32 schedule](../../refs/schedule-catalog.tsv#L94) at 73,231 bytes, the ideal shared setup, one raw proposal per early level, and an honest root and query fixed before setup. Nothing here changes the protocol, the sampler, the retry budgets or the proof format.

Labels: **Proof** means a written proof in this note. **Sketch** means an argument that is not complete. **Archive** means a written or Lean-checked result elsewhere in the archive, cited where used. **Certificate** means exact integer arithmetic in [counts.py](counts.py). **Toy check** means exhaustive enumeration at small parameters in [decouple.py](decouple.py). **Experiment** means a numerical measurement in [selfref.py](selfref.py). **Conjecture** and **open** mean what they say. Nothing here is Lean-verified.

## Errors and gaps found

1. **The premise that every T1 row is uniform or zero for every root is too strong.** [carry](../../carry/argument.md#a-single-active-boundary-entry) proves less for a row whose only active entry is one digit slot: every set of at most 128 output coordinates is uniform, conditional on the exposed group and outside an exception below $2^{-338}$. It does not prove the row uniform. Eight S1 rows allow this (67, 74, 78, 85, 89, 96, 100, 107), at least one in each of blocks 23–28 (**certificate**). For such a row an honest root can make the T1 row a self-referential map. In a small model its law is far from uniform and changes with the revealed setup row ([section 5](#5-where-a-fixed-source-law-fails), **experiment** at small parameters, not a proof at full size).
2. **The "hard case" of the task cannot occur as stated.** The map from setup rows 0–3 to $T_0[I_b]$ sends 256 big entries to at most 211, so it is never injective. Given $T_0[I_b]$ and all other setup rows, rows 0–3 keep at least 45 free ring dimensions per sign, and the block's nine T1 rows use at most nine. The self-referential regime exists only inside a single-slot row (item 1).
3. **Section 5.1 of [uncovered.md](../images/uncovered.md#51-t1-blocks-2328) left the rank-deficiency mass of its family uncomputed.** It is at most $2^{-1179645}$ ([section 4.2](#42-structured-low-rank-the-family-of-section-51), **proof** plus **certificate**).
4. I found no other error in the files I read ([uncovered.md](../images/uncovered.md) with its review, [carry](../../carry/argument.md), [frequency](../../frequency/argument.md), [foldlaw](../../foldlaw/argument.md), [marginal.md](../../directl3/marginal.md)).

## Answers in brief

1. **There is a theorem, but not for every root.** If one S1 row of block $b$ stays free after revealing every setup entry outside rows 0–3, the T0 images of the block and the other eight T1 rows, then all six images of block $b$ in rows 4–9 are jointly uniform given all of that, within $2^{-19840}$ plus the mass of the exception ([Theorem 3](#33-one-free-row-is-enough)). A stronger variant asks all nine rows to be free and gives an exact product law ([Theorem 2](#32-all-nine-rows-free)).
2. **The exception is bounded for three classes of roots**, not for all: near-full rank ($r\ge419$ of at most 422), one S1 row with enough fresh rank (6 to 46 units, depending on the root), and the family of section 5.1. See [section 4](#4-when-the-exception-is-small).
3. **The condition cannot be removed inside this method.** Two explicit honest roots show it. In one the exception has probability one although the conclusion still holds. In the other the source law depends on the revealed row, by a constant in a small model. In the cases I could check, the image is still uniform by another argument. I found no honest root with a non-uniform image. See [section 5](#5-where-a-fixed-source-law-fails).
4. **Weyl differencing is not needed.** For a fixed digit pattern the T1 form is linear in rows 0–3, so every character of the T1 rows is an exact sum over the same list event as before, with a phase ([Proposition 4](#34-the-characters-are-list-sums)). The quadratic regime is the single-slot row only.
5. **Inside one L3 column** the high-row cell of a block 23–28 is uniform and independent of the column's other high-row cells whose sources are fixed by T0, coins or T1 of fixed rows, under one condition per column ([Theorem 5](#6-one-l3-column)). Cells in rows 0–3 and cells of blocks 6–9, 15 and 29 are not covered.
6. **What stays open** is one inequality: a bound, for every root, on the chance that a chosen S1 row falls into the span of the list and the other rows ([section 7](#7-what-is-open)).

## 1. Setting

Notation follows [frequency](../../frequency/argument.md#setting). $q=2^{32}-99$, $F=\mathbb F_q$, $R_m=F[X]/(X^m+1)$ for $m=2048,128$, each a product of two fields $F_\pm$ of degree $m/2$. A nonzero short polynomial, or a nonzero difference of two short polynomials in the ranges used here, is a unit and is identified by either component ([short-entry property](../../carry/argument.md#local-linear-observations), **archive**).

Write the setup as $U=(x,v)$. Here $x$ is big entries 0–255 (T2 rows 0–3) and $v$ is everything else (rows 4–9 and the tail). $M$ is the root's digit matrix and $T_0=MU$. For a block $b\in\{23,\ldots,28\}$:

* $I=I_b$ is the set of T0 images whose eleven slots meet S1 rows $8b-124,\ldots,8b-116$. Sizes are 82, 210, 210, 210, 211, 211 (**certificate**, matches [layout.txt](../../retained/layout.txt)).
* $z=T_0[I]=A x+B v$ with $A=M_I$ on columns 0–255.
* $S=S_z$ is the $9\times256$ matrix of those S1 rows. Its entries are fixed data or digit slots of $z$. $T_1[k]=\langle S_k,x\rangle$.
* $y$ is the 16,384 words of the block (half, seven whole, half), $s=\operatorname{digits}(y)$ is its 1,024 short entries of $R_{128}$, and $Y_a=\langle s,U_a\rangle\in R_{128}$ is the image in row $a$.

Let $C$ be a set of whole big entries outside rows 0–3 that we reveal. The two uses below are $C=$ row $a$ alone and $C=$ everything outside rows 0–3. Define the **list**
$$
 W_C=\{\omega\ \text{a functional of }x:\ (\omega,0)\in\operatorname{rowspace}(M_I)+\operatorname{span}(e_c:c\in C)\}.
$$
It is the set of functionals of $x$ that $(z,U_C)$ determine. It depends only on the root. It is stable under multiplication by $R_{2048}$, because $T_0$ products and revealed entries are whole ring elements, so it splits as $W_{C,+}\oplus W_{C,-}$ with $F_\pm$-dimensions $a_\pm\le\operatorname{rank}_\pm A\le211$. For $C=$ everything, $W_C=\operatorname{rowspace}(A)$.

[retained](../../retained/argument.md#one-block-at-a-time) realises a unit digit at a chosen row and column by a constant polynomial (**archive**). The examples below use 0/1 digit matrices with several units per row or column. I assume these are admitted roots by the same construction; I did not check admission.

## 2. Three ways an image can be uniform

All three are exact statements about $Y_a=\langle s,U_a\rangle$.

* **Fiber** ([frequency](../../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank), **archive**). Reveal $z$ and $y$. Then $s$ is fixed and $U_a$ is uniform on a coset. $Y_a$ is uniform unless a multiple of $s$ lies in the projection of the observation space onto row $a$. This fails when $T_0[I]$ determines row $a$.
* **Independent source** (**proof**, one line). If $s$ is independent of $U_a$, then given $s\neq0$ the image is exactly uniform, because some entry of $s$ is a unit and its partner in $U_a$ is uniform. No hash lemma is needed. With a distance: for any fixed law $\mu$, the distance of $(s,Y_a)$ from "$s^*\sim\mu$, then $Y$ uniform if $s^*\ne0$ and zero otherwise" is at most $\mathbb E_{U_a}\,d_{TV}(\operatorname{law}(s\mid U_a),\mu)$. The toy check confirms this inequality on sixteen roots (columns `dep` and `TV0` of [decouple.log](decouple.log)).
* **Split hash** (**proof** in section 3.3). If one part $s_J$ of the source is independent of everything else, including $U_a$ and the rest of $s$, then $U_a$ acts as a hash key on $s_J$ and the leftover hash lemma applies with the roles as in section 5.1 of uncovered.md.

The second and third need a statement about the source given the revealed row. Sections 3 and 4 supply it.

## 3. Theorems

### 3.1 The law of the T1 rows on a fiber

**Lemma 1 (proof).** Fix the root. Conditional on $z=\zeta$ and $U_C=c$, the vector $y$ is uniform on a coset of $\Lambda(\zeta)^\perp$, where $\Lambda(\zeta)$ is the set of scalar functionals $\lambda$ of $y$ whose pullback $x\mapsto\lambda(\text{slices}(S_\zeta x))$ lies in $W_C$.

*Proof.* Given $(\zeta,c)$ the tape is uniform on a coset of $K=\ker M_I\cap\{U_C=0\}$, and $S_\zeta$ is fixed, so $y$ is an affine image and is uniform on a coset of the image of $N=\operatorname{proj}_x K$. The annihilator of $N$ is $\{\omega:(\omega,0)\in K^\perp\}$ and $K^\perp=\operatorname{rowspace}(M_I)+\operatorname{span}(e_C)$, so it is $W_C$. A functional $\lambda$ vanishes on the image of $N$ exactly when its pullback annihilates $N$. ∎

Toy check: on every fiber where the list test passes, the conditional law of the T1 rows is exactly uniform (`fiber_uniform=True` on sixteen roots).

### 3.2 All nine rows free

Call $\zeta$ **good** if for each sign no nonzero $F_\pm$-combination of the nine whole rows of $S_{\zeta,\pm}$ lies in $W_{C,\pm}$. This implies $\Lambda(\zeta)=0$: a scalar functional of nine ring elements is a pairing with nine ring elements, one of its two components is nonzero, and a functional of the slices is a functional of the whole rows. It is stronger than $\Lambda(\zeta)=0$, because $\Lambda$ sees only half of each end row. The counts of section 4 bound this stronger event.

**Theorem 2 (proof).** Let $y^*$ be uniform on $F^{16384}$ and independent of $U_C$. For every root,
$$
 d_{TV}\big((y,U_C),\,(y^*,U_C)\big)\le\Pr[z\ \text{not good}].
$$
Hence, for the rows $a$ contained in $C$, the tuple $(s,(Y_a)_a,\text{rest of }U_C)$ is within the same distance of the ideal tuple in which the $Y_a$ are independent, uniform on $R_{128}$ and independent of $s^*$ and of the entries of $C$ outside those rows when $s^*\ne0$, and all zero when $s^*=0$.

*Proof.* By Lemma 1 the law of $y$ given $(z,U_C)$ is uniform whenever $z$ is good. Goodness depends on $z$ only. Average. The second claim applies the independent-source argument of section 2 with distinct rows as independent keys. ∎

Toy check: `TV(y,k) <= P(bad)` and `TV(s,Y) <= P(bad)` hold on all sixteen roots.

The theorem is exact but demanding. A zero or repeated S1 row makes $z$ bad with probability one. Dropping such rows from the count would repair that case, but section 5 shows a deeper failure, and Theorem 3 avoids both.

### 3.3 One free row is enough

Fix one S1 row $k'$ of the block. Let
$$
 H=\big(U_C,\ z,\ T_1[k'']\ \text{for the other eight rows }k''\big).
$$
Call $z$ **good for $k'$** if for both signs $S_{k',\pm}\notin W_{C,\pm}+\operatorname{span}_{F_\pm}(S_{k'',\pm}:k''\ne k')$.

**Theorem 3 (proof).** Let $\rho$ be the set of rows $a\in\{4,\ldots,9\}$ contained in $C$, and let $w$ be the number of words of $T_1[k']$ inside the block (2,048 for the seven interior rows, 1,024 for the two end rows). For every root,
$$
 d_{TV}\Big(\big(H,(Y_a)_{a\in\rho}\big),\ \big(H,\text{independent uniform on }R_{128}^{\rho}\big)\Big)
 \le\Pr[z\ \text{not good for }k']+\tfrac12\,q^{-(w-128|\rho|)/2}.
$$
For six rows and an interior $k'$ the last term is below $2^{-19840}$; for an end row it is below $2^{-3968}$ (**certificate**).

*Proof.* Given $z$ the other eight T1 rows are linear in $x$. As in Lemma 1, on a fiber of $H$ the element $T_1[k']$ is uniform on $R_{2048}$ exactly when no nonzero multiple of $S_{k'}$ lies in $W_C$ plus the span of the other rows, in either component. So for good $z$ the slice $y_{k'}$ is uniform on $F^{w}$ and independent of $H$. Its digits $s_J$ fill a set $J$ of whole small entries, because the packing lays digits out in 256-word chunks of 16 small entries ([prefix.hpp](../../law/prefix.hpp#L163)). Every other entry of $s$ is a function of $H$. Therefore $Y_a=\langle s_J,U_{a,J}\rangle+\rho_a(H)$. For distinct inputs $s_J\ne s_J'$ the difference has a unit entry, so over a uniform key the hash values collide with probability exactly $q^{-128}$ per row, independently across rows. The collision probability of $s_J$ is $q^{-w}$. The leftover hash lemma gives mean distance at most $\tfrac12\sqrt{q^{128|\rho|-w}}$ over a uniform key that is independent of the source ([2011/088](https://eprint.iacr.org/2011/088)). The key $U_{a,J}$ is a function of $H$, its marginal law is uniform, and on good fibers the source is independent of $H$, so the mean over $H$ of the conditional distance equals the mean over the key. Add the mass of the bad fibers. ∎

What this buys over the fiber method: the conclusion holds given the whole of row $a$, given $T_0[I]$, and given the rest of the source. It does not need any freedom in row $a$. It covers all six high rows at once, where [frequency](../../frequency/argument.md#choose-three-rows-before-seeing-the-images) certifies three rows, chosen before the image values are seen.

Toy check: `TV(H,Y) <= P(bad') + lhl` holds on all sixteen roots, with the hash term computed exactly. At toy size the hash term is 0.288, so this tests the inequality and not its strength.

### 3.4 The characters are list sums

Take $C=$ everything outside rows 0–3, so $z=Ax+c$ with $c$ a function of $U_C$.

**Proposition 4 (proof).** For every scalar functional $\lambda$ of the T1 rows and every $c$,
$$
 \mathbb E\big[e(\lambda\cdot T_1)\mid U_C\big]
 =\mathbb E_{z}\Big[\mathbf 1\{\lambda S_z\in\operatorname{rowspace}(A)\}\;e\big(\eta_{\lambda,z}\cdot(z-c)\big)\Big],
$$
where $z$ is uniform on $c+\operatorname{im}A$ and $\eta_{\lambda,z}$ is any solution of $\eta A=\lambda S_z$.

*Proof.* Group $x$ by the value of $Ax$. On a group, $S_z$ is fixed and $x\mapsto\lambda S_zx$ is affine on a coset of $\ker A$. Its character sum vanishes unless $\lambda S_z$ annihilates $\ker A$, and then it is constant, equal to $\eta\cdot Ax$. ∎

Toy check: the two sides agree to $10^{-15}$ for 3 roots, 3 keys and 25 frequencies, at two sizes.

Consequences. The digit vector enters only through the list event, so there is no quadratic sum over a digit box to difference. The absolute value of a character is at most the probability that $\lambda S_z$ lies in the list. The phase can make it much smaller, as in the first example of section 5. A full bound for every root needs control of that phase, which is the same question one level down (a digit-dependent functional $\eta(z)$ paired with $z$).

## 4. When the exception is small

Let $r=r_++r_-$ be the rank of $M_I$ over all 2,560 columns, as in frequency. Three counts follow. All use the same two facts (**archive**): a short vector in a fixed space of dimension $m$ over $F_\pm$ is fixed by $m$ pivot entries, each with at most $8^{2048}$ values; and a full digit pattern of the nine rows fixes every complete T0 image, so it has probability at most $q^{-1024(r-4)}$.

### 4.1 Near-full rank

**Count C1 (proof, by the count of [frequency (1)](../../frequency/argument.md#counting-low-rank-observations) with its prefix-only space replaced by $W_C$).** If for both signs
$$
 16r>64+3\,(1992+a_\pm+8),
$$
then the nine whole T1 rows are free modulo $W_C$ outside an event of mass below $2^{-2030}$, and Theorem 2 applies.

*Proof.* The count of frequency chooses $j$ basis rows, each with at most $8^{2048\cdot249}$ patterns, and fixes each other row by $a+j$ pivots. It uses only that the space is fixed before $z$ and has dimension $a$. The exponent $249j+(9-j)(a+j)$ increases in $j$ for $a\le211$, so $j=8$ is the binding case (**certificate**). ∎

The threshold is $r\ge380$ at $a=0$, 392 at $a=64$, 404 at $a=128$ and 419 at $a=210$ or 211 (**certificate**). Full rank gives 420 or 422, so the condition holds for every list. At $a=210$, losing one dimension in each sign already fails. So C1 covers roots whose 210 or 211 rows are independent, and roots of rank at least 380 whose row space barely meets rows 0–3 and the revealed entries. A root in general position on the first 640 columns with zero tail and $C=$ row $a$ has $a_\pm=0$. C1 never applies to block 23, where $r\le164$.

### 4.2 Structured low rank: the family of section 5.1

**Count C2 (proof).** Suppose the nonzero rows of $M_I$ fall into classes of equal rows. Let $\nu$ be the number of distinct (class, slot) pairs among the $9\times256$ positions. For $\lambda\in F_\pm^9$ let $\Phi_\lambda:F_\pm^\nu\to F_\pm^{256}/W_{C,\pm}$ send slot values to $\lambda S$, and let $\varrho$ be the least rank of $\Phi_\lambda$ over nonzero $\lambda$ and both signs. Then
$$
 \log_2\Pr[z\ \text{not good}]\le 3+262144+6144(\nu-\varrho)-32768\,(r-4),
$$
and $r-4$ can be replaced by $r$ when every class has a complete image in the block.

*Proof.* For fixed $\lambda$ the bad slot patterns form a subspace of dimension $\nu-\operatorname{rank}\Phi_\lambda$, which holds at most $8^{2048(\nu-\varrho)}$ short vectors. The projective $\lambda$ over both signs number slightly more than $2q^{8192}$; the constant $2^3$ absorbs the excess. Each pattern fixes the class images. ∎

For the family $M[i,64a+(i\bmod64)]=1$ on $I_b$, $b\in\{24,\ldots,28\}$: $W_C=0$ for every $C$, $r=128$, $\nu=704$. The slot variables repeat with period $704=11\cdot64$ and the nine rows start at offsets that are multiples of 64, so $\Phi_\lambda$ is 64 copies of a $4\times11$ matrix whose rows are four consecutive cyclic shifts of a vector $\lambda'\in F_\pm^{11}$ that carries the nine $\lambda_k$ and two zeros. Four shifts are dependent only if $\lambda'$ is annihilated by a divisor of $X^{11}-1$ of degree at most 3. Over $F_\pm$, of size $q^{1024}\equiv3\pmod{11}$, the factors have degrees 1, 5, 5, so $\lambda'$ would be constant, and it has two zeros. Hence $\varrho=256$ (**proof**). The order computation is a **certificate**. The enumeration of all 19,682 combinations over $\mathbb F_3$, the full $256\times704$ system for block 24 over $\mathbb F_3$, and the control over $\mathbb F_{23}$ where the claim fails are sanity checks in other fields with the same or a different factor pattern; they do not certify $F_\pm$. The bound is
$$
 \Pr[z\ \text{not good}]\le2^{-1179645}.
$$
So in this family, up to that distance, all six high images of the block are uniform, independent of each other, of the source and of the other setup rows, except when the source is zero (mass $q^{-16384}$), where they vanish. This completes section 5.1 of uncovered.md, whose bound was conditional on this rank.

For 210 independent rows C2 passes only for $a\le127$ (**certificate**), where C1 already applies.

### 4.3 One row with fresh rank

For a row $k'$ let its **fresh rank** $\rho_{k'}$ be $r$ minus the rank of the rows of $M$ whose images touch some other row of the block. It is at most 46, because an S1 row holds 22 or 23 complete images (**certificate**).

**Count C3 (proof).** For both signs,
$$
 \log_2\Pr[z\ \text{not good for }k']\le 2+6144\,(a_\pm+8)-32768\,(\rho_{k'}-4).
$$

*Proof.* The other eight rows have at most $q^{1024(r-\rho_{k'})}$ patterns. Given them, $S_{k'}$ lies in a fixed space of dimension at most $a_\pm+8$ and has at most $8^{2048(a_\pm+8)}$ patterns. Each full pattern has probability at most $q^{-1024(r-4)}$. ∎

With a margin of 2,048 bits, the fresh rank needed is 6 at $a=0$, 9 at $a=18$, 18 at $a=64$, 30 at $a=128$, 42 at $a=192$ and 46 at $a=211$ (**certificate**). So Theorem 3 holds for every root that has, in some S1 row of the block, three complete images whose rows of $M$ are jointly independent modulo the span of the rows feeding the other S1 rows of the block, in both signs, as long as the list is trivial. For block 23 use row 66 or 67, which are T0-only; the list has dimension at most 82, and the fresh rank needed at $a=82$ is 21.

### 4.4 What the three counts leave out

Roots with $r<419$ in which every S1 row of the block has small fresh rank and which are not a periodic family. Example: any root whose rows in $I_b$ span few dimensions without the exact period of section 4.2. For these the conclusion is plausible and unproved (section 7).

## 5. Where a fixed source law fails

**Example A: the exception has probability one, the T1 row is still uniform (proof for the row only).** Take an S1 row $k$ whose images all have the same row $m$ of $M$. Put the eleven 0/1 vectors $\pi_e=\sum_{j\equiv e\,(11)}e_j$ on columns 0–255 as rows of $M$ at eleven images of other S1 rows of the block, and set every other row of $M_I$ to zero. Let $m$ be supported on columns 0–255 and outside the span of the $\pi_e$ in both signs. Then $S_k=\sum_eD_e(t)\,\pi_{e'}$ lies in $\operatorname{rowspace}(A)$ for every tape, where $t$ is the common image and $D_e$ its digit slots. So $z$ is never good and never good for $k$. But $T_1[k]=\sum_eD_e(t)\tau_e$ with $\tau_e=\langle\pi_e,x\rangle$ uniform and independent of $t$, so $T_1[k]$ is uniform unless $D(t)=0$ (mass about $q^{-2048}$). In this root the whole source is a function of $x$, so it is independent of every row $a\ge4$ and the independent-source argument of section 2 gives exact uniform images. Conditioning on all of $z$ is what destroys the freedom. Proposition 4 sees this: the list indicator is 1 and the phase averages to $\Pr[D(t)=0]$. I did not prove the joint law of the nine T1 rows here, and for $m$ with a part on row $a$ the independence needs a further argument that is not written. A variant with one complete image in row $k$ and its eleven columns as unit rows elsewhere behaves the same way (found in [review.md](review.md)).

**Example B: the source law depends on the revealed row (proof of the structure, experiment for the size).** Take a single-slot row, for example row 74 of block 24, where image 221 leaves one slot in column 255 (**certificate**). Set $M[221]=e_{255}+\beta$ with $\beta\ne0$ short on row $a$, and every other row of $M$ that touches row 74 to zero. Then
$$
 T_1[74]=D(g(t))\cdot x_{255},\qquad t=x_{255}+\langle\beta,U_a\rangle,
$$
where $D$ holds eight digit planes of one native group $g(t)$ of 256 words. Given $U_a$ this is the map $u\mapsto D(g(u))\,(u-c)$ with $c=\langle\beta,U_a\rangle$. For each value of the group it sends an affine space of dimension 1,792 to another one, and $q^{256}$ such spaces in general position do not tile $F^{2048}$ (**sketch**). In the small model of [selfref.py](selfref.py) the image covers 39 to 48 percent of the space, the distance from uniform is 0.52 to 0.61, and the distance between the laws for two values of $c$ is 0.57 to 0.64, with no decrease from $p=31$ to $p=1009$ ([selfref.log](selfref.log), **experiment**). One overlap of two pieces removes only a tiny fraction, so the sketch shows the law is not exactly uniform and no more. That "the law of $s$ given the revealed row is close to one fixed law" fails by a constant rests on the small model only. I have no proof at full size.

The image is still uniform in Example B when every other row of $M_I$ is zero (**proof**). Row 75 holds the other ten slots of image 221, in columns 0–9. The list is spanned by $e_{255}$ and the only other nonzero row is row 74, also on column 255. So $z$ is good for $k'=75$ unless slots 1–10 of $t$ all vanish, and Theorem 3 applies. With $\beta=0$ the source does not read row $a$ at all, and the independent-source argument is exact. If further images pin row $a$, I expect Theorem 3 to apply to one of the rows they make live, but that case is **not proved**, and the toy root `self-ref + pin` gives no support for it (`P(bad')` is 1 there and `TV0` is 0.067 at toy size). The toy roots `self-ref row 0`, `self-ref, no key` and `self-ref + pin` in [decouple.log](decouple.log) have `dep` equal to 0.448, 0 and 0.362.

**No counterexample to uniformity.** I found no honest root with a non-uniform image. A root that defeats all three mechanisms would need every live part of the source to depend on row $a$, and row $a$ to be pinned by images that create no free S1 row. A probability-one obstruction of one row needs the span of its possible digit patterns inside the list, and that is not confined to single-slot rows (Example A and its variant). What a rank count can support is weaker: a complete image adds eleven directions to the pattern span of its row and one to the rank of $M_I$, so the list cannot contain the pattern span of every live row at once (**sketch**, not written out). **Conjecture:** no honest root gives a non-uniform image in blocks 23–28, rows 4–9.

## 6. One L3 column

A column holds digit plane $d$ of images $(b_i,a_i)$ with distinct rows of one parity ([uncovered.md, section 1](../images/uncovered.md#1-where-the-cells-of-one-column-come-from)). Call a cell **high** if $a_i\ge4$. The 288 cells of blocks 23–28 in rows 4–9 lie in 288 different columns; 96 of those columns have a second high cell in blocks 16–22 and 208 have one in blocks 0–5 or 10–14 (**certificate**, [counts.log](counts.log)).

**Theorem 5 (proof).** Fix a column with a high cell $(b,a)$, $b\in\{23,\ldots,28\}$, and an S1 row $k'$ of block $b$ that is whole inside it. Let $I^+$ be $I_b$ together with the T0 images that fix the sources of the column's high cells in blocks 0–5 and 10–14. Let $C$ contain the rows of all high cells of the column. Let
$$
 H=\big(U_C,\ \text{coins},\ T_0[I^+],\ T_1[k'']\ \text{for the eight other rows of block }b,\ T_1\ \text{rows of the column's high cells in blocks 16–22}\big).
$$
Let $\varepsilon$ be the probability that $S_{k'}$ lies in $W_C(I^+)$ plus the span of all the other observed S1 rows, in either sign. Then
$$
 d_{TV}\big((H,Y_{b,a}),\,(H,\text{uniform})\big)\le\varepsilon+\tfrac12q^{-960},
$$
and every high cell of the column in blocks 0–5, 10–14 and 16–22 is a function of $H$. So the cell $(b,a)$ is uniform and independent of all of them jointly.

*Proof.* The sources of blocks 0–5 and 10–14 are functions of T0 images and coins ([foldlaw](../../foldlaw/argument.md#which-response-digits-are-available), [uncovered.md, section 2](../images/uncovered.md#2-covered-and-uncovered-rows-per-block)). The sources of blocks 16–22 are digits of T1 rows of fixed S1 rows, which are in $H$ and are linear in $x$. Their setup rows are in $U_C$. Then repeat the proof of Theorem 3 with the larger observation list. ∎

Count C3 bounds $\varepsilon$ with $a_\pm=\dim W_{C,\pm}(I^+)$ and $8$ replaced by the number of other observed T1 rows (17 with one block of 16–22). In this adapted count $r$ and the fresh rank are still taken on $I_b$, and only $a_\pm$ comes from $I^+$. The needed fresh rank is 8 at $a=0$, 20 at $a=64$, 32 at $a=128$, 44 at $a=192$ (**certificate**).

Limits, stated plainly.

* **Rows 0–3.** A cell in rows 0–3 multiplies part of $x$, the randomness that drives $T_1$. It is not a function of $H$. Each column has one or two such cells. Nothing here covers them.
* **Blocks 6–9, 15, 29.** Their sources read products that involve rows 0–3. Not covered.
* **Large unions.** $W_C(I^+)$ grows with $I^+$. If $A_{I^+}$ has rank 256 and the row space lies in rows 0–3 and $C$, there is no freedom left and $\varepsilon=1$. Block 14 brings 710 images. For a root in general position on 640 columns with zero tail and $C$ equal to three rows, $a_\pm=\max(0,|I^+|-192)$ capped at 256 (**inferred**, not computed on a root): fine for $|I^+|=338$, not for 466 or more. A nonzero tail in general position gives $a_\pm=0$.
* The two-cell statement of [uncovered.md, section 6](../images/uncovered.md#6-judgement) for blocks 12, 13, 16–22 is unchanged and is not improved here.

For the [one-column charge](../../directl3/marginal.md): where the condition holds, a column's high cell in blocks 23–28 can be treated as an independent uniform cell given its high neighbours in the listed blocks. This is a statement on the initial law for a root class. It does not yet lower the charge for every root.

## 7. What is open

**Open inequality.** For every honest root and every block $b\in\{23,\ldots,28\}$ whose source is not identically zero, find an S1 row $k'$ of the block and $\varepsilon_b$ with
$$
 \Pr_z\Big[S_{k',\pm}\in W_{C,\pm}+\operatorname{span}_{F_\pm}(S_{k'',\pm}:k''\ne k')\ \text{for some sign}\Big]\le\varepsilon_b ,
$$
with $C$ = everything outside rows 0–3 and $\sum_b\varepsilon_b$ far below the 1,492 ppm budget. This note proves it when $\rho_{k'}\ge4+\lceil(6144(a_\pm+8)+2050)/32768\rceil$ (C3), when $r\ge419$ (C1), and for the family of section 4.2 (C2). As stated it can fail with probability one for a particular row (Example A), so the row must be chosen from the root.

**Why the counts stop.** A pivot count saves 6,144 bits per lost dimension, because a subspace of codimension one can still hold a fraction $8^{-2048}$ of all short vectors. The row has 32,768 bits per unit of fresh rank. When the rows of $M_I$ are dependent across S1 rows, a row has no fresh rank: its digits are a function of the other rows' images, and the event is "the digits of an integer combination of images lie in the span of the digits of those images and a fixed list". That is a statement about carries. No count that treats digit patterns as free can reach it.

**What would close it.** Either a carry lemma (for independent uniform $t_1,\ldots,t_g$ and a nonzero short integer combination $\tau$ that is not one of them, the digit slots of $\tau$ lie in a fixed space of dimension $m$ plus the $F_\pm$-span of the slots of $t_1,\ldots,t_g$ with probability at most $2^{-c}$, with $c$ explicit), or control of the phase in Proposition 4.

**The single-slot rows.** Section 5 proves the image uniform in Example B only when the rest of $M_I$ is zero. The pinned case is open. Block 28 with row 100 needs its own treatment, because the other ten slots of image 802 lie in row 99, outside the block; there the fiber method applies when $\beta\ne0$ and nothing else pins row $a$, and the independent-source argument when $\beta=0$ (**sketch**). The small model suggests that a statement of the form "the T1 rows of a block are jointly uniform given the other setup rows, for every root" should not be expected.

## 8. Checks

| File | What it checks | Kind |
|---|---|---|
| [decouple.py](decouple.py), [decouple.log](decouple.log) | Lemma 1, Theorem 2, the independent-source inequality, Theorem 3 and Proposition 4 on sixteen roots at two toy sizes over $\mathbb F_5$, all tapes enumerated | toy check |
| [selfref.py](selfref.py), [selfref.log](selfref.log) | Law of the single-slot map for six $(p,d)$ and two offsets | experiment |
| [counts.py](counts.py), [counts.log](counts.log) | Image counts per block, the eight single-slot rows, thresholds of C1 and C3, the rank and the bound of C2, the column census, the hash exponents | certificate |

Run each with `python3 -B`, standard library only. The toy check takes 30 seconds, the others under 5.

The toy model has one ring coordinate and two digit slots per image, so it tests the logic of the lemmas and not the full-size counts. C1, C2 and C3 are proved in the text and their arithmetic is in `counts.py`; they are not tested by enumeration. Theorem 5 has no separate check.

An independent reader checked the note; its findings are in [review.md](review.md). It confirmed Lemma 1, Theorems 2, 3 and 5, Proposition 4 and the three counts, reran the three scripts, and found one false sketch statement and several overstated claims in section 5. This version includes those corrections. It did not check foldlaw, the Lean files, the archive's pattern-count facts, root admission or the cited papers.

## 9. Papers

IACR library, four keyword searches and eight claim-graph searches (snapshot `dae075a2…`), on: leftover hashing with a source that depends on the seed; leftover hashing over rings with short inputs and leakage; inner products of a digit decomposition with a uniform vector; exponential sums of quadratic forms over boxes; the image of a self-referential map; short vectors in a linear subspace; a hash key correlated with its input; a uniform matrix applied to its own short decomposition.

* [Leftover Hash Lemma, Revisited (2011/088)](https://eprint.iacr.org/2011/088): the standard lemma used in Theorem 3. It needs the seed independent of the source.
* [Leftover Hash Lemma(s) Over Cyclotomic Rings (2025/1080), p. 7](https://eprint.iacr.org/2025/1080): leakage may depend on the input, but the public matrix must be uniform and independent of the leakage. Theorem 3 meets this by making the hashed part of the source independent of everything revealed.
* [Tighter Bounds for the Oblivious Bit-Fixing Inner Product Extractor on Biased Seeds (2026/654), p. 7](https://eprint.iacr.org/2026/654): reports a proof flaw in earlier work where the classical lemma was applied to a seed fixed after seeing the source, and proves a lemma for a seed uniform on a subset. Same hazard as Example B. Its lemma needs a uniform source and collision bounds we do not have for the single-slot map.
* [Seedless Condensers for Efficiently Samplable Sources (2025/1783), p. 2](https://eprint.iacr.org/2025/1783), already cited in uncovered.md: no seeded extractor survives a seed-dependent source in general.
* [Class-Average Differential Uniformity (2024/763), p. 8](https://eprint.iacr.org/2024/763): a uniform-matrix average for an input fixed independently of the matrix, stated as not a fixed-instance result. Same shape as Theorem 2.
* Quadratic forms on digit boxes, character sums over boxes with Weyl differencing, the image of a map $u\mapsto D(u)u$, and counts of short vectors in a subspace: the library returned no relevant record ([2024/1755](https://eprint.iacr.org/2024/1755) on exponential sums in linear cryptanalysis is unrelated). The carry lemma of section 7 was not found either.
