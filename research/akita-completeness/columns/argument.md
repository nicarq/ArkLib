# From signed coefficients to the squared excess of a column

## Experiment

Use the [one-group direct route](../exterior/argument.md#experiment), its fixed independent root and opening point and the [corrected response radices](../reference/model.py). There is no offloading. The probability over histories first uses one independent proposal per early stage and a uniform tape with every setup address reused exactly as in the construction. We transfer to ideal setup words and first-passing early proposals at the end. At any reached history, each L3 attempt uses fresh independent masks.

There are 512 positions, 12 rows, 128 coefficients per cell and 31 signed entries per mask. Let $E_j$ sum the squared physical coefficients over all 12 cells in column $j$. A physical coefficient has magnitude at most 16. For one output scalar, condition on the supports. The negacyclic signs can be absorbed into independent fair signs, giving a sum of at most $N=372$ terms with integer magnitudes $a_i\le16$. Its absolute value is at most 5,952 so integer lifting is valid. The first excluded values of the two base-32 digits are 496 and $-529$. By symmetry use the two upper tails at 496 and 529. All later unions allow arbitrary dependence between output scalars.

## A bound indexed by variance

Sort the nonzero magnitudes in decreasing order. With the supports fixed, define $v=\sum_i a_i^2$. For maximum allowed step $h$, remaining sum of squares $v$ and integer threshold $t$, write $F(h,v,t)$ for a uniform upper bound on the probability of reaching $t$ or more with at most 372 signs. We bound a class of possible lists, without drawing new magnitudes. A different worst suffix can be used after either sign.

For $t>0$ start from zero when $h=0$ or $v=0$. Use zero also for $t>372h$. If $v<h^2$ a step of size $h$ is impossible, so use $F(h-1,v,t)$. Otherwise take
$$
 F(h,v,t)=\min\left(\tfrac12,
 \max\left\{F(h-1,v,t),\,
 \tfrac12\left(F(h,v-h^2,t-h)+F(h,v-h^2,t+h)\right)\right\}\right).
$$
If the largest term is smaller than $h$ the first branch applies. Otherwise condition on the first sign and keep the same ceiling $h$ on the remaining magnitudes. Symmetry gives the half bound at every strictly positive threshold. [Signed.lean](Signed.lean) proves the reflection identity, monotonicity, support cutoff and descending-list induction given a nonnegative table satisfying the boundary and one-step inequalities. The smaller-ceiling branch ensures that the induction inequality applies for any actual largest step at most $h$.

For $t=-u$ with $0\le u<16$, symmetry gives
$$
 \Pr[S\ge-u]=\tfrac12(1+\Pr[|S|\le u]).
$$
If $h>u$ and $v>372u^2$, the number of terms above $u$ is at least
$$
 r=\left\lceil\frac{v-372u^2}{h^2-u^2}\right\rceil.
$$
Fix all signs except those of $r$ such terms. Any two strictly nested sets of positive signs change the sum by more than $2u$. Consequently the sets putting the sum inside the interval form an antichain, bounded by Sperner's theorem. Use
$$
 F(h,v,-u)=\tfrac12\left(1+2^{-r}\binom r{\lfloor r/2\rfloor}\right).
$$
Use one if the test does not apply or $r>372$. The latter state is infeasible. Larger negative thresholds are never consulted and may also use one. [tieFamily, heavyCount and crossing](Charges.lean) verify these implications. The central binomial proportion stays the same at the transition to even $r$ and multiplies by $r/(r+1)$ at odd $r$.

[signs.cpp](signs.cpp) uses upward integer rounding at scale $2^{60}$. The ring buffer has 257 consecutive variance slots because $1\le h^2\le256$. Entries beyond $372h$ remain zero. At the two positive thresholds the sum of the two bounds is at most one. [signs.sha256](signs.sha256) pins all 95,233 resulting rows for $0\le v\le95232$.

## Removing the support conditioning

Put $x_i=a_i^2/256$ for each **input** coefficient in the column before support selection. For each rotation the conditional probability bound uses $v/256=\sum_{\rm selected} x_i$. [energy.py](energy.py) builds an increasing convex polygon $H$ on $[0,372]$ dominating the two-tail table at every $v/256$. The construction starts from a lower convex hull of the integer nodes, raises it by a factor of 1.04 and adds a small rounding allowance. The proof uses the exhaustive test of the resulting inequalities at every integer variance and the increasing slope check. There is no assumption of convexity of the original tail probabilities.

For a capacity $e$, first allow any vector $0\le x_i\le1$ with sum at most $e/256$. Increase entries until the sum equals $e/256$. This preserves the upper bound because $H$ is increasing. The sum over rotations of the expected $H$ is convex in this vector. With two fractional entries, vary them in opposite directions at fixed sum. One endpoint is at least as large. Thus at most one fractional entry is needed at a maximum. Interpolate it between zero and one, so it suffices to price vectors with exactly $m$ active unit entries for the two adjacent integer totals. If $e<256$, Cauchy gives $S^2\le372e<496^2$ directly. This justifies a zero price at the origin even though $H(0)$ includes a rounding allowance.

Condition on one [colex cylinder](../selection/law.py) per row of the original sampler. Such a cylinder has mass $\binom nk/2^{98}$, fixes $31-k$ positions and selects $k$ uniformly among the first $n$. At one rotation, let $A,B,C$ count the active positions in the forced, optional and unused parts of a row. The number hit in the optional part has the distribution of the sum of $B$ draws **without replacement** from a population with $k$ ones and $n-k$ zeros.

For any increasing convex test of the total number hit this contribution is bounded above by $B$ independent Bernoulli variables with parameter $k/n$. To see this, start with deterministic population parameters zero and one, sample $B$ indices without replacement and use independent Bernoulli values conditional on the sampled indices. Equalizing two parameters at fixed sum leaves the zero- or one-selected contributions unchanged after averaging. When both are sampled the gain is the squared parameter difference divided by four times the nonnegative second difference of the test, as in [flatten](Charges.lean). A maximizer of minimum sum of squared parameters on the compact fixed-sum set must have all entries equal. Do this for each row and then equalize all $m$ parameters, including forced ones and unused zeros. This is where the calculation uses one trial per active input rather than per selected sign.

For a fixed rotation $r$, the resulting bound is
$$
 f_m(p_r)=\mathbb E H(\operatorname{Bin}(m,p_r)),\qquad
 mp_r=\sum_{\rm rows}(A+kB/n).
$$
The Bernstein derivative identities show that $f_m$ is increasing and convex because first and second differences of $H$ at integers are nonnegative. The mean of $p_r$ over rotations is exactly $31/128$ for $m>0$ since each active input is hit at 31 of the 128 rotations per support. Use the [rotation correction](../exterior/Rotation.lean) with unit entries. Summing
$$
 d_-=31(128-n)+(31n-126k)_+,\qquad
 d_+=95(31-k)+(126k-31n)_+
$$
over the 12 cylinders gives $\Delta_-,\Delta_+$. Then
$$
 \frac{31m-\Delta_-}{126m}\le p_r\le\frac{31m+\Delta_+}{126m}.
$$
Round the endpoints outward to multiples of $1/1024$ within $[0,1]$. Bound the rotation average by the chord of $f_m$ at $31/128$. The implementation uses exact binomial sums rounded up on a $2^{-60}$ grid. The [existing correction convolution](../exterior/rotation.py) keeps total $\Delta_+\le2100$. Give discarded mass cost one per scalar.

## The scalar table

Let $S_0=512\cdot10^9$. Multiply the average scalar bound by $128 S_0$ and round upward. Interpolate the two integer activation totals only when both prices are strictly below $S_0$, so a prior clipping cannot affect interpolation. One can also use the [earlier bound](../exterior/argument.md#a-sharper-score-for-a-fixed-l3-witness) at any energy. Both calculations bound the same sum of scalar probabilities whenever their price is below $S_0$. Otherwise a price of $S_0$ alone makes the final union bound trivial. The [table](table.txt) takes the smaller available price at each multiple of 50 and the suffix minimum over larger capacities. Beyond the table use $S_0$.

Write $C(e)$ for the price rounded up to the next capacity. For any history the one-attempt probability is bounded by
$$
 p\le\min(1,\sum_{j<512} C(E_j)/S_0).
$$
One mask is reused in all positions. No product of probabilities across positions is used. For example $C(51500)=991483779$ gives $(991483779/10^9)^{4096}<2^{-50}$ under the common limit 51,500. [verify.py](verify.py) checks that strict comparison and the analogous bound $2^{-560}$ at 51,000.

## What remains in a column

Follow the [earlier block geometry](../exterior/argument.md#which-images-are-covered) and [low-digit coverage test](../mixed/argument.md#which-positions-are-covered). In physical cell coordinates the L2 response occupies slots $0,\ldots,3071$, the E2 partials slots $3072,\ldots,3311$, the T2 image digits slots $3312,\ldots,5711$, the binary coefficients slots $5712,\ldots,5903$, and the rest is zero. Column $j$ takes all slots congruent to $j$ modulo 512. A low cell is slot $3i$ for response position $i$. There are two low cells per column before testing coverage.

* Cover the low cells in each of the nine position groups whose associated class has at least two nonzero S1 rows among rows 0 through 59. This choice uses the L0 proposal before observing the uniform setup. Replace their energies by 4,928. A group without that support keeps its actual low energies.
* Cover T2 blocks $12,13,16,\ldots,22$ for every root. If, over both CRT fields, the last 1,920 digit columns of the root span its full column space, a second plan covers blocks $0,\ldots,5$, $10,\ldots,14$ and $16,\ldots,28$. These are the [90 and 240 polynomial cases](../carry/next.md#extension-using-a-local-rank-test-on-the-root). Each block contains 10 polynomials in 80 cells starting at $3312+80b$. Replace the covered cell energies by 4,816.
* Charge 224 to each of the 192 binary cells by the squared packing identity. Keep all other energies unchanged. This includes the actual middle digits after the carry, high digits, partials and all uncovered images.

Call the result $B_j$. For $j<80$ put $t=1$, otherwise $t=0$. For $b_0=44500$, $b_1=49000$ put $y_j=(B_j-b_t)_+$ and $W=\sum_j y_j^2$. The two plans use the same baselines. Their $B_j$ need not agree. No part of the prover computes these statistics.

## Joint column inequality

Let $d_i$ be an energy minus its replacement for each covered low or image cell at column $j$. Write $D=\sum_i d_i$. We have $E_j\le b_t+y_j+D$ pointwise. Work off the events where a covered low cell exceeds 8,800 or a covered image cell exceeds 7,616. There are at most two covered low cells, and at most $m=2$ or $4$ image cells respectively. Pad the deviations with zeros to $n=2+m$ terms. Then $D\le K=2(8800-4928)+2800m$.

Use the clipped quadratic from [Residual.lean](../exterior/Residual.lean),
$$
 H_t(x)=q_t\left((x+a_t/(2q_t))_+^2-(a_t/(2q_t))^2\right).
$$
Here $q_t$ is the quadratic coefficient in the table, independent of the field modulus. Set $g_0=280000000$ and $g_1=680000000$.

| Plan | $W$ limit | $n$ | $K$ | $\beta$ | $(a_0,q_0)$ | $(a_1,q_1)$ |
|---|---:|---:|---:|---:|---:|---:|
| All roots | 1,000,000,000 | 4 | 13,344 | 150 | (48000,45) | (114000,80) |
| Tail span | 300,000,000 | 6 | 18,944 | 300 | (44000,80) | (99000,124) |

For every price step starting at $e$, [budget.py](budget.py) finds slopes $0\le s\le l$ and verifies by exact fractions
$$
 C(e)\le g_t + l(e-b_t)-(l-s)K-
 \frac{n(s-a_t)^2}{4q_t}-\frac{l^2}{4\beta}.
$$
It checks the singleton zero and every interval at its first integer through $b_t+K+\lfloor\sqrt{W_{\rm limit}}\rfloor$. This covers all possible actual energies on the event under consideration. Slopes are chosen near the maximizer of the right side. Their optimality is unnecessary. Increasing the input within one step can only increase that side for fixed slopes.

Since $s x-(s-a_t)^2/(4q_t)\le H_t(x)$ for $s\ge0$ and $ly-l^2/(4\beta)\le\beta y^2$, use $lD-(l-s)K\le sD$ to obtain
$$
 C(E_j)\le g_t+\beta y_j^2+\sum_i H_t(d_i).
$$
[The Lean argument](Charges.lean) checks the two scalar inequalities and their composition in theorem column. The reduction applies even when all retained values depend on every covered value. It never fixes the middle digits before estimating the low digits. An excessively large value of one column need not be discarded individually.

## Joint probability and stopping

After summing the inequalities, the deterministic charge is at most
$$
 432g_0+80g_1+\beta W_{\rm limit}.
$$
Bound the two remaining sums by separate marginal estimates. We do not multiply their probabilities.

1. **Low cells.** Use the [low-plane moment argument](../mixed/argument.md#moment-calculation) with the new coefficients. In its notation $d_i\le X_i$, so $H_t(d_i)\le H_t(X_i)\le a_t X_i+q_t X_i^2$. At each fixed early draw the set of eligible groups is fixed. The upper norm bounds for the sum over all groups also cover a subset, by adding nonnegative bounds for the missing groups. A single covered cell exceeds 8,800 with probability at most
$$
 u_c=\min_{k=2,4,\ldots,64}
  \frac{M_k+\epsilon\,9408^k}{(8800-4928)^k}.
$$
Use $1024u_c$ for the common cutoff event. If $L$ is the upper tenth norm computed by [total_norm](../mixed/moments.py), the low penalty exceeds $A$ with probability at most $(L/A)^{10}$. The charges $A/S_0$ are 0.225 and 0.300. This uses the adaptive test after the L0 draw, so there is no assumption about a subset chosen by the root succeeding.
2. **Image cells.** Apply [the block calculation](../exterior/argument.md#how-often-does-the-score-exceed-the-residual) with the new coefficients, cutoff $D=2800$ and exponent 34. For each block with $w$ of its 80 cells at $j<80$, [threshold](../exterior/cost.py) computes the least integer charge $J_w$ passing the outward-rounded truncated moment test for the specified tilt. The probability of a cutoff or charge violation is bounded by
$$
 u_i=B\left(2^{-19450}+
 \frac{q}{q-99\cdot1280}\left(80\Pr_{\rm digits}[X>7616]+2^{-34}\right)\right)
$$
for $B=9$ or 24, $q=2^{32}-99$. Here $X$ is one packed cell in the independent digit comparison and $X$ has the exact [coefficient recurrence](../reference/prices.py). A zero image block contributes only nonpositive penalties. Only the marginal bound for each block is used.

Let $u=1024u_c+(L/A)^{10}+u_i$. For a selected model and $W$ within budget, off the two exceptional events the one-attempt bound is
$$
 r=(432g_0+80g_1+\beta W_{\rm limit}+A+\sum_b J_{w(b)})/S_0.
$$
The [certificates](budget.tsv) give $r\le0.907796$ and $r\le0.980225$. The [setup transfer](../exterior/argument.md#how-often-does-the-score-exceed-the-residual) allows at most $2^{23}$ independent ideal setup words within total variation $q/2^{64}$ of uniform per word, reusing the same word at repeated addresses. The early first-passing density factor is at most 1.009. Thus the exception plus retry probability is at most
$$
 1.009(64u^9)^{1/10}+r^{4096}.
$$
The power uses independent fresh L3 attempts conditional on history. [The integer checks](budget.py) compare the tenth powers after subtracting the retry term. They give less than $2^{-21}$ for the general calculation and $2^{-20}$ for the second. For eligible roots one may also use either successful test. Union the two pre-transfer errors, counting the identical low-cell cutoff once, and use the larger retry bound. The result is still below $2^{-20}$. This yields the [two residual probability statements](README.md).

These statements do not divide by the probability of $J$. Neither the distribution of $W$ over all honest histories nor the entire completion of the later levels follows from this reduction.

## Literature and verification

The [search record](graph.json) preserves six IACR Graphify queries, a catalog search, the frozen graph identifier, paper hashes, claim identifiers and cited pages.

* [Tight Constants in Talagrand's Boolean Convolution Inequality, Lemma 5.3, p. 39](https://eprint.iacr.org/2026/2032.pdf#page=39) uses an antichain to bound small intervals for a mixture of independent variables. Here the large terms can have different magnitudes. Fixing the remaining signs leaves uniform subsets and the direct Sperner bound above.
* [LaBRADOR, p. 31](https://eprint.iacr.org/2022/1341.pdf#page=31) uses a variance and maximum-coefficient comparison in a projection argument. We use both as discrete state variables. The [dynamic programming argument for Rademacher sums, §3.2.1](https://arxiv.org/pdf/2306.07811#page=7) gives related precedent for recursive bounds on sign sums. The present recurrence is an upper bound on unnormalized integer tails.
* [Decryption-Failure Rate with Multidimensional Lattice Decoders, p. 10](https://eprint.iacr.org/2026/1924.pdf#page=10) distinguishes error in the event definition from error in the law and discusses nonlinear reuse. Here the accepted interval stays exact. Histories are fixed before using the power for independent retry proposals.

The [replay](replay.sh) builds the Lean modules with warnings as errors, compares all twelve axiom lists, regenerates the signed-sum and scalar tables, checks all numerical inequalities and reruns the [corrected histories](../reference/profiles.cpp). [Additional checks](verify.py) compare individual bounds with exact signed-sum counts, check central binomial rounding, enumerate several sampling populations and test the dual inequalities against integer deviations. The lower-level tables are not kernel-certified. Neither the full sampler comparison nor the probability transfer and its link to the protocol has been mechanized end to end.
