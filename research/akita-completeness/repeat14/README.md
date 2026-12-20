# Repeated images in block 14

**Result.** For the [direct fp32 experiment](../historymass/README.md#experiment), with a fixed admitted input satisfying the condition below, the joint probability of reaching L2 with the [block-14 score](../freshrow/README.md#what-follows-for-every-root) $Z\ge150000$ is at most **17 parts per billion**. This includes the earlier repeated-image example $T_0[j]=U_{j\bmod300}$ and arbitrary placements and repetitions of scalar combinations of setup entries. There is no lower bound on rank or restriction on the number of copies. The proof stays at 73,231 bytes.

The resulting trial estimate is
$$
 \Pr[R_2,F]\le 43\cdot10^{-9}+\Pr[R_2,W_{150}\ge2347000].
$$
The [residual event](../freshrow/README.md#what-follows-for-every-root) still contains the other image and response costs. This is not a bound of 43 parts per billion on L3 failure. The general completeness question remains open.

## Which inputs qualify

Let $U$ be the common setup tape of 2,560 elements of $R=\mathbb F_q[X]/(X^{2048}+1)$, $q=2^{32}-99$, and take the 710 rows $T_0=MU$ used by this block. The T2 matrix reads the first 640 big entries in ten bands of 64, each split into sixteen consecutive small entries of 128 coefficients. A column of $M$ is aligned here if every entry is supported on multiples of 256. The linear combinations can vary by image.

A simple sufficient condition is that the first 640 columns are aligned. The remaining 1,920 columns are unrestricted. If those first 640 columns vanish, the source is independent of the ten bands and the outputs are either zero or conditionally uniform, by [shortness](../retained/argument.md#scope). Otherwise any nonzero entry among the aligned columns supplies the pivot below. The period-300 construction has 300 active columns. Replacing 300 with any integer from 1 to 710 also satisfies the condition.

The proof uses a weaker test. Replace the output bands by independent uniform reference outputs one at a time, **in the analysis**. At each step with band $a$, choose an aligned column $k$ with some $M[j,k]\ne0$. Set
$$
 r=\lfloor(16768+11j)/256\rfloor,\qquad b=64a+2(r-64).
$$
Only $k,b,b+1$ need to be aligned. They may overlap. The choices are made before setup and can differ across steps. In testing them we may add linear combinations of columns outside the still-used bands to each of these still-used columns. This is a triangular change of variables on the uniform tape. It leaves every still-used T2 multiplier unchanged and permits arbitrary rank and polynomial coefficients in the other columns. Choose $k$ among the still-used columns when using this change of variables. An already replaced output is a separate uniform value. If there is no change of variables, $k$ can be anywhere in the tape.

The need for a separation remains. For example an uncorrected $1+X$ multiplier carries the last coefficient of one half into the next. The [mixed difference check](layout.log) detects failure of this split. It says nothing about the actual rejection probability in that case.

## Split the randomness before exposing the images

Fix all earlier setup-independent coins except the L1 point $\rho\in K^{12}$, where $K=\mathbb F_{q^4}$. Begin on the [one-proposal experiment](../retained/argument.md#scope), before L0 or L1 selection. The calculation uses [the actual base-8 layout](../moving/history.hpp#L122), [opening evaluation](../moving/points.hpp#L87), [base-16 digits and packing](../law/prefix.hpp#L11) and [small products](../law/response.hpp#L4).

Choose a nonzero coefficient at $256l$ in $M[j,k]$. Let $A$ be the 128 coefficients of tape entry $k$ beginning at offset $-256l\bmod2048$. Let $B$ consist of the odd-numbered small entries in big entries $b,b+1$, using zero-based indices. Thus $B$ contains sixteen small entries. Hold the rest of the tape $W$ fixed. Even when $k=b$ or $b+1$, $A,B$ are disjoint and independent uniform. No copies of an image are resampled.

A big coefficient at offset $256c+16g+i$ has $0\le g,i<16$. Its digit $d$ occupies chunk $11c+d$, so the group $g$ and index $i$ survive all carries. Shifting by a multiple of 256 preserves both. At fixed $W,\rho$ the contributions to every partial opening satisfy the following split.

* For $g<8$ the eight extension values with indices $16v+g$, $0\le v<8$, depend only on $A_g$, the corresponding sixteen variables in $A$.
* For $g\ge8$ they depend only on $B$. Any fixed contributions are allowed.

The digits at different positions are taken separately. Packing is linear. Thus the entire packed source has the exact form $s_A(A)+s_B(B)$, with constants assigned to their own positions. The odd small source entries in row $r$ encode the odd extension coordinates 1 and 3 of the 128 opening values. Indeed the base-16 decomposition groups 256 words into two small entries per digit plane. This ordering is important. Write $V(A)$ for the odd extension coordinates of the $g<8$ part of row $r$. Distinct $V$ give distinct packed contributions in the sixteen selected positions, by recomposition and invertibility of packing.

## Collision probability for one group

Write $H=\mathbb F_{q^2}$ and $\pi:K\to\mathbb F_q^2$ for selection of coordinates 1 and 3. In the [extension basis](../moving/points.hpp#L39), $e_2^2=2$ and $2$ is a nonsquare since $q\equiv5\bmod8$. Hence $\ker\pi=\langle1,e_2\rangle=H$. For any $a\ne0$, $x\mapsto\pi(ax)$ has fibers of size $q^2$. The pair $x\mapsto(\pi(ax+u),\pi(dx+v))$ is injective if $d/a\notin H$. A nonzero difference in the kernel would express $d/a$ as a quotient in $H$. See [projectedPair](Repeated.lean).

Fix $W$ and $g<8$. Compare two independent values of $A_g$ at the same point. For each of the eight indices $16v+g$, the difference of the openings is a multilinear polynomial. Take its slope in the bottom bit of $i$. At the Boolean slot $h=(16768+11j)\bmod256$ of row $r$, the eight digit chunks are the **first eight digits of the same word** for each $i$. The sixteen raw words there are independent uniform, since the chosen coefficient acts invertibly on the corresponding sixteen coordinates. The other seven coefficients of the aligned multiplier send those variables to different chunks. All offsets are fixed.

For $i=2t,2t+1$ take the difference of the two word-digit differences, giving eight independent vectors indexed by $t$ in $[-14,14]^8$. Each vector has largest atom at most $\alpha=\lceil q/8^8\rceil/q=256/q$. Hold three words fixed. The remaining eight digits specify a residue modulo $8^8$ in the centered interval. Any line through zero meets this alphabet in at most 29 points, by one nonzero coordinate of its direction. Thus the probability that the eight vectors span at most one dimension is at most $8(29\alpha)^7$. Union over a nonzero vector that specifies the line, including the all-zero case by assigning an arbitrary line to a zero pivot.

Otherwise two slope polynomials $a,d$ are linearly independent over $K$, witnessed by a nonzero two-by-two minor of these Boolean evaluations. Their degree in the other eleven point variables is at most eleven. With $Q=q^4$, the probability that $a=0$ is at most $11/Q$. When $a\ne0$ and $d/a\in H$, union over the $q^2$ nonzero-polynomial tests $d-ca=0$ for $c\in H$. This costs at most $11q^2/Q$, and hitting the first projected value still costs $1/q^2$ over the fresh bottom coordinate. Otherwise the projected pair costs at most $1/Q$. This uses only the elementary polynomial zero bound over the field. The output pair is chosen from the digit tables before drawing the point.

Consequently, if $c_g(W,\rho)$ is the conditional collision probability of the selected projected values in group $g$, then
$$
 \mathbb E_\rho c_g(W,\rho)\le\varepsilon=8(29\alpha)^7+23/Q<2^{-123}.
$$
At fixed $W,\rho$ the $A_g$ are independent. The total conditional collision probability of $V$ is $\prod_g c_g\le S^8$, where $S=\sum_{g<8}c_g$. Averaging the product as if the groups used independent points would be unjustified.

## The term going back into the same tape

Take a character of the remaining outputs nontrivial on band $a$. The phase contains terms in $A$ alone, terms in $B$ alone, and two cross terms. The first cross term multiplies $B$ by the corresponding sixteen entries of $s_A(A)$. The reverse term multiplies the single small entry $A$ by its matching entry of $s_B(B)$ if that tape position is still used. The latter entry is obtained by packing at most 64 variable logical digits, since $g\ge8$ at exactly 64 of its 128 positions. It takes at most $16^{64}=2^{256}$ values. These are labels for the proof. The prover transmits none.

Let $z_t(A,B)$ denote the phase with the reverse label held at $t$ and $l(B)$ the real label. If $V(A)\ne V(A')$, the average over $B$ of $z_t(A,B)\overline{z_t(A',B)}$ vanishes. The terms in $B$ alone cancel, and one of the sixteen coefficient differences is a nonzero small-ring unit by the bound $2\cdot30^2<q$. Its uniform multiplier translates the output in band $a$ arbitrarily. For equal $V$ use the bound one.

Cauchy–Schwarz outside the $A$ average, followed by the sum over all labels, gives
$$
 |\mathbb E_{A,B} z_{l(B)}|^2
 \le \mathbb E_B|\mathbb E_A z_{l(B)}|^2
 \le \sum_t\mathbb E_B|\mathbb E_A z_t|^2
 \le 2^{256}\prod_g c_g .
$$
This step never conditions the tape on the realized label. [gram, oneLabel, labelBound and fourthPowerBias](Repeated.lean) check the finite comparison given cancellation. The conditional character bias is at most $2^{128}S^4$.

## Returning to the actual reached score

Use the [nonnegative polynomial $f$, range $M_f$, Fourier norm $L_f$ and uniform mean bound $B_f$](../freshrow/argument.md#the-score-test). Replacing band $a$ by a uniform value cancels the other frequencies exactly. At fixed $W,\rho$ the difference of expectations is bounded above by
$$
 \min(M_f,L_f2^{128}S^4)\le M_f2^{42} S
$$
since $L_f2^{128}\le M_f2^{168}$. This follows by splitting at $2^{42}S=1$. Thus one replacement costs at most $8 M_f2^{42}\varepsilon$. This estimate permits a **different** split for each of the ten replacements. The other bands can depend on the same setup throughout. With the original first-passing transfer,
$$
 \Pr[R_2,Z\ge150000]\le
 \frac{251}{250}\frac{B_f+80M_f2^{42}\varepsilon}{f(150000)}
 \le 17\cdot10^{-9}.
$$
The correction for all ten comparisons is below $10^{-13}$. See [the exact arithmetic](budget.log), [clipFourth, selectGroups and accumulate](Repeated.lean). This conclusion concerns one signed score. It does not give a complete distribution of the remaining images.

## Verification and sources

Use `PYTHON=/path/to/python-with-numpy bash research/akita-completeness/repeat14/check.sh` with the checkout's Mathlib packages, Lean 4.36.0 and C++20. [The audit](axioms.log) covers twelve new comparison lemmas and one reused lemma. The packing, polynomial slope argument and embedding into the honest experiment are written mathematics. The [C++ control](layout.cpp) uses four evaluations of the archived packing and opening routines with a period-300 map on a sparse synthetic tape. It checks both cross terms, including a case where the reverse term is nonzero. It does not sample the honest law.

The [Graphify record](graph.json) pins the claims and checked PDF digests. [Quadratic Extractors](https://eprint.iacr.org/2026/2775), [page 8](http://192.168.1.112:8765/v1/papers/2026/2775/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=8), motivated taking a difference inside Cauchy–Schwarz. [Leakage-Resilient Extractors against Number-on-Forehead Protocols](https://eprint.iacr.org/2025/1126), [page 6](http://192.168.1.112:8765/v1/papers/2025/1126/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=6), also discusses successive Cauchy–Schwarz arguments. [Tighter Bounds for the Oblivious Bit-Fixing Inner Product Extractor on Biased Seeds](https://eprint.iacr.org/2026/654), [page 25](http://192.168.1.112:8765/v1/papers/2026/654/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=25), illustrates why selecting coordinates based on the seed needs extra analysis. Here the coordinate choices are fixed by the root.
