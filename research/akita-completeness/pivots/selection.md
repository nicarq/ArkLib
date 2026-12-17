# Comparing the actual B2 pair with an independent pair

[Six-block hypotheses](README.md) · [Fresh images](argument.md) · [All cases](orders.tsv) · [Exact calculations](pair_checks.py)

For $L=R=P=E=1$, replacing both B2 outputs by a fresh uniform pair in the analysis changes the joint probability of passing the L3 coefficient check by less than $2^{-64}$. This holds for the intersection of the pass events for any fixed set of proposals. For the first 32 proposals, the probability of no hit changes by less than $2^{-32}$. For a normalized raw energy score at the first hit within that prefix, with zero on no hit, its expectation changes by less than $2^{-31}$. These are comparisons on the good part of the original probability space. Neither rejection probability is thereby bounded on its own.

## 1. What is held fixed?

Let $G$ denote reaching the two-fold model and passing the [specified early and window tests](argument.md). Only include reach conditions determined without exposing the clean slots used below. Pre-sample an ideal sequence of fresh L3 proposal masks independently of the remaining setup. Each proposal reuses twelve masks across all positions. We may freeze this sequence while comparing experiments. This covers the [unfiltered coefficient-only test](../law/response.hpp#L109) with interval $[-528,495]$. Other selection rules require checking their dependence on the witness separately.

Keep the standard theorem's images at $a\in\{5,7,8,9\}$. There are $m=4+3L+4R+4P(1+E)$ such images, up to 19. Their free slots start at big slot 320. By the [rank argument](argument.md) these $m$ images $X$ are jointly uniform given the outside setup, other images and allowed earlier observations on each good fiber. This includes the whole A3 and B2 matrix setup. A3 uses the first 256 big slots and B2 uses the first 300. The window tests depend only on outside data. Charge bad certificates once separately.

The [B2 product](../law/response.hpp#L4) has two rows and 2,400 columns. Both use all eight radix-16 digit polynomials of every image. Set $M=q^{128}$, $K=M^m$, $N=M^2$. For an outside observation $z$, the B2 output is
$$
Y=b(z)+A(z)D(X).
$$
Here $D$ lists the $8m$ digit polynomials before [trace packing](../law/prefix.hpp#L32). For $T_2[b,a]$ the matrix entries come from small addresses $2400r+8(10b+a)+d$ for $r=0,1$ and $0\le d<8$. They are distinct. The marginal law of $A$ on the **original ideal tape** is uniform. Other outside observations may depend on $A$.

Compare with $Y'$ independently uniform in $R_{128}^2$, retaining the same outside data and $X$. Regenerate both compression spans from the respective pair. The [assembly](../moving/source.hpp#L14) uses the pair directly at row 11 columns 80–143 and its reduced product with the fixed prefix at columns 208–239. The other compression spans use D2. Each polynomial is packed separately. Write
$$
\Delta f=\mathbb E[{\bf 1}_G f(z,X,Y)]-\mathbb E[{\bf 1}_G f(z,X,Y')].
$$
These are unnormalized expectations. There is no claim for a fixed matrix or conditional on an arbitrarily rare history.

## 2. Why we can reveal some digits

Let $C(X)$ record any fixed selection of $e$ digit polynomials. The choice precedes the setup draw. There are at most $B=16^{128e}=2^{512e}$ values. For distinct inputs, one digit polynomial differs. Its difference has coefficient magnitudes at most 15 and hence is a unit by [the two-factor test](argument.md#1-which-units-are-available). Varying the corresponding two entries of $A$ gives any pair of differences. Exactly a $1/N$ fraction of matrices give a collision. [pairCollision](Pair.lean) proves the counting implication.

For each leakage value $c$, let $k_c$ be its number of preimages and $n_{A,c,y}$ the count with $AD(X)=y$. Uniform averaging over matrices gives
$$
\mathbb E_A\sum_y(n_{A,c,y}-k_c/N)^2=k_c(1-1/N)\le k_c.
$$
The square counts ordered pairs. The diagonal contributes $k_c$, and each other pair contributes $1/N$ before centering. For unequal cell sizes use $2s|v|\le v^2+s^2$ for $s>0$ and sum over cells. Average total variation of the joint leakage and output is at most
$$
\frac{K+BNs^2}{4sK}\le\frac{3}{4s}\quad\text{when }BNs^2\le2K.
$$
[compressionEvent](Compression.lean) handles a single cell and any test in $[0,1]$. [pairComparison and leakageCost](Pair.lean) give the matrix version and the sum over cells.

At fixed outside state, shift the test by $b(z)$. Translation preserves a uniform pair. On each good fiber $X$ is uniform. For each matrix $A$, average that shifted test over its original outside states with weight $\mathbf 1_G$. This gives an admissible test $w(A,c,y)$ in $[0,1]$. Missing mass contributes zero. Equivalently, bound by a nonnegative function of $A$ alone and drop the good indicator before averaging over the original uniform setup. No fresh draw of an already observed matrix is needed.

Thus $|\Delta f|\le 3/(4s)$ for any $[0,1]$ score of outside data, the pair and the specified leakage. A signed score in $[-1,1]$ costs twice this by centering.

* **Whole images.** Withhold any three high images. Use $B=M^{m-3}$ and $s=2^{2048}$ since $2^{4096}<2M$. The error is below $2^{-2048}$. Images 297–299 occupy columns 56–79 of row 11. [The direct check](exercise.cpp) reconstructs both actual outputs using the 24 corresponding digit columns plus the other terms.
* **Individual digits.** Reveal up to $8m-17$ digit polynomials with $s=2^{256}$. The budget holds since $(2^{32}/q)^{128(m-2)}<2$ for $4\le m\le19$. Put $\epsilon=3/(4\cdot 2^{256})$. The error is at most $\epsilon$. The observed digits can share field words with the hidden digits.

## 3. Local energy moments

Digit $d$ of an image occupies absolute small slot $3312+8(10b+a)+d$ of $S_3$. Its column is this number modulo 512. In the largest case the 152 high digits touch 128 distinct columns. Groups starting at columns 72, 472 and 488 each receive two images for eight consecutive columns. Thus 24 columns are double and 104 are single. The other 384 columns need no leakage.

Any 111 specified columns use at most $111+24=135=8m-17$ high digits. All other local data are determined by the outside values, these digits and the pair. The smallest case has $m=4$ and allows any 15 columns. The [table](orders.tsv) lists guaranteed orders for whole-image and digit-level comparisons for all cases.

Use the weighted raw score $W$ in [proposal](../law/response.hpp#L114) with weights repeating $1,2,2,2$. Row 9 is zero because its image indices correspond to zero $S_2$ rows 16–22. Packed inputs have magnitude at most 16. The 11 remaining rows use masks of weight 31, so each raw coefficient has magnitude at most $11\cdot31\cdot16$. Each column's weights sum to 224. The full raw score is bounded by $B_0=512\cdot224(11\cdot31\cdot16)^2$. For $1\le r\le111$ in the largest case,
$$
|\Delta (W/B_0)^r|\le\epsilon.
$$
A power of an average is the average of products indexed by ordered tuples with replacement. Each tuple uses at most $r$ distinct columns. The averaging coefficients are nonnegative and sum to one. [momentComparison](Moments.lean) proves this step. It costs no factor $512^r$.

## 4. One proposal or any fixed intersection of passes

For each column $j$, let $a_j$ be one when every proposal in a fixed list fits at $j$. The joint pass indicator is the product of all 512 indicators. Correlation between the masks across columns causes no problem. Put all unmarked columns into an outside multiplier $w\in[0,1]$ that can also use the pair. For the marked columns $J$, expand
$$
 w\prod_{j\in J}a_j
 =2^{-|J|}\sum_{S\subseteq J} w\prod_{j\in S}(2a_j-1).
$$
A term omitting at least 17 high digit polynomials costs at most $2\epsilon$. Otherwise charge the trivial bound 2. In the largest case the number of terms with fewer than 17 omitted digits is
$$
D=\sum_{2i+j\le16}\binom{24}{i}\binom{104}{j}=6082855039547259581.
$$
Here $i,j$ count omitted double and single columns. Hence $|\Delta(\text{joint pass})|\le 2\epsilon+2D/2^{128}<2^{-64}$. [productExpansion and productError](Admission.lean) justify the expansion and transfer. [Exact arithmetic](pair_checks.py) checks the counts twice and the margin. No coefficient signs are treated as independent across positions.

For other shapes use the counts in [orders.tsv](orders.tsv), where a gate entry $b$ denotes error below $2^{-b}$. When only $E$ drops to zero, $b=44$. The smallest case needs a different argument. Its 32 marked columns are single. Let $x$ count how many of them fail. Interpolate a degree-15 polynomial $p$ taking alternating values $+1,-1,\ldots$ at the integers
$$
1,2,3,4,6,9,12,15,18,21,24,27,29,30,31,32.
$$
Its absolute value is at most one on all integers 1 through 32 and $p(0)=484501/2275$. Thus $p(x)/(1+p(0))$ uniformly approximates the all-pass indicator with error at most $2275/486776$. In the binomial basis the $k$-th forward difference at zero multiplies $\binom{x}{k}$, a sum of products of $k$ failures. Each product needs at most 15 marked columns. Summing the arithmetic approximation error on both sides and the absolute coefficients times $\epsilon$ gives error below **0.0094**. The rational check covers every integer in the domain.

## 5. Raw energy and selection together

Continue with the largest case. Multiply the joint pass event by any $[0,1]$ score of $r$ specified columns. Put their checks into $w$ with this score and expand on the other marked columns. There are at most $D$ expensive terms since every omitted set is still an omitted set of the original expansion. The denominator decreases by a factor at most $2^r$. The error is therefore below $2^{r-64}$. This applies also to a normalized moment of order $r$ by averaging ordered tuples.

For the selected raw score use $V=W/(512\cdot224\cdot528^2)$ on a pass. Away from a pass, clip the column scores to one before averaging, so the local score remains bounded everywhere. On a pass the formula is unchanged. This also works for the weighted low or high digit energies normalized by $512\cdot224\cdot16^2$ since both digits are in $[-16,15]$. Products of local scores use their total degree. The low and high planes need no independence assumption.

Write $A_i$ for passing attempt $i$, starting at zero. For the first hit before $t$, use
$$
 F_{t,r}=\sum_{i<t} V_i^r A_i\prod_{k<i}(1-A_k).
$$
For $r=0$ this is the hit indicator. The term for $i$ expands into $2^i$ signed intersections, each including the current pass. [firstHitComparison and prefixCost](Admission.lean) give
$$
 |\Delta F_{t,r}|\le (2^t-1)2^{r-64}.
$$
At $t=32$ the errors are below $2^{-32}$ for the hit or miss probability, $2^{-31}$ for the first raw moment and $2^{-30}$ for the second. These are **joint moments with the hit**, without division by its probability.

For the original [4,096 attempts](../joint/admission.md), put $p_t=\Pr_{\rm independent}[G,\text{no hit before }t]$. Both tails are nonnegative, bounded by their respective no-hit probabilities. Taking their maximum gives
$$
|\Delta F_{4096,r}|\le p_t+(2^r+1)(2^t-1)2^{-64}.
$$
The protocol still uses every scheduled attempt. The [joint-profile calculation](../reference/argument.md#7-transferring-the-selected-score) now bounds both tails at $t=13$ on qualifying classes. An estimate across arbitrary reached histories is still needed. With independent trials at each ideal history, a proof that one-draw rejection is at most $\rho$ outside joint mass $\eta$ would give $p_t\le\eta+\rho^t$. The earlier numerical certificates for other observation classes do not supply that hypothesis here.

## 6. Scope of the result

The comparison pays for replacing B2 in these particular observables only. It does not give total variation for the whole witness together with its deterministic compression. It does not cover the distribution of all A3 images, the final partials or L4 acceptance. The [small-field test](pair_checks.py) gives average variation $632/6561$ but variation $164/243$ after conditioning on equal matrix rows. A fixed-history claim would be stronger than this argument supports. The generic inequalities are in Lean. The schedule-specific substitutions and the conditioning argument are written out above, with rational and physical checks outside Lean.
