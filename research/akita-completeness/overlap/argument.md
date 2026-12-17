# A larger L3 score budget under shared setup

## Statement and scope

Use the [30-variable direct fp32 profile](../refs/schedule-catalog.tsv#L94), one group, with the [corrected radices](../reference/model.py). Fix an admitted root and ordinary query independently of setup and the honest coins. Work in the [ideal paged setup experiment](../fullrank/review.md#why-the-setup-comparison-is-exact-here), with one value per address, a fresh ideal stream for each new page, and independent fresh ideal draws at distinct proposal and point labels. Write $J$ for reaching L3 and $H$ for exhausting all 4,096 L3 coefficient proposals. Use joint probabilities throughout. A deterministic expansion from a concrete seed has no such guarantee from this argument.

Let $V$ be the score below. Then
$$
 \Pr[J\land H] \le \Pr[J\land V>3{,}000{,}000{,}000]+796605/10^{12}.
$$
The exact rational check gives the slightly smaller additive constant $796604/10^{12}$. The displayed version rounds the pre-proposal terms and the power separately to match [reachedBound](Prices.lean). All changes are in the proof of the probability bound. The challenge stream, number of attempts, public parameters and 73,231-byte proof stay fixed.

## Scoring a history

Use the [physical slots](../columns/argument.md#what-remains-in-a-column) of $S_3$. Column $j$ contains the twelve slots congruent to $j$ modulo 512. Write $t=1$ at $j<80$, otherwise $t=0$. Start with the physical energies and make the following substitutions for the analysis.

* Replace the low cells of any whole [eligible groups](../shifts/argument.md#probability-accounting) by 4,928. Keep all other response cells, including the actual middle digits after carry and the high digits.
* Charge [partial openings](../excess/argument.md#charges-before-the-point) at their earlier values $c_{bj}$ calculated from $S_2$ before the shared point. Use the 192 binary charges of 224.
* Use the [126 designated images](../foldlaw/argument.md) with their prescribed local selection, one tuple per block. Take all ten in blocks 12, 13 and 16–22, three in 0, 3 and 23–28, two in 1, 2, 4, 5, 10 and 11. Complete any choice to the prescribed size by a fixed rule on a failed local observation. Failures of the rank guarantee are charged separately. A choice based on the local observations used by the rank proof is allowed. Choosing the highest-energy images after seeing the output would require another bound.
* For each of the 1,008 designated digit cells of energy $X$, substitute $\min(X,4816)$. Its omitted amount is exactly $z=(X-4816)_+$, by [keepSmaller](Prices.lean). Leave the 174 other images unchanged.

Let $B_j$ be the resulting column sum, $b_0=44500$, $b_1=49000$, and $y'_j=(B_j-b_t)_+$. Set
$$
 V=5\sum_{j<240}(y'_j)^2+2\sum_{240\le j<512}(y'_j)^2 .
$$
One may minimize over whole eligible low groups. For the same offers this score is at most either earlier score, including omission of whole image blocks, by monotonicity. The [earlier plans](../retained/argument.md#two-tests-for-the-same-history) can also exploit larger image sets on special roots. The present calculation uses the stated counts even there.

## The common shift within a lane

Use the [low-digit Fourier comparison](../mixed/argument.md#comparison-for-a-whole-group-of-low-digits) with the [restricted event](../shifts/argument.md#probability-accounting) $G$ for the extended groups. The charge for $G^c$ is part of the rank and activation allowance below. Keep $1_G$ on both sides of the Fourier comparison. On its smoothed side fix the original raw coefficients, and add the common fair choice of 0 or 2 in each lane and the independent multiples of four at all sites. The low deviation from 4,928 is at most
$$
 X=\sum_i w_i\big(d_i^2-22+(d_i\bmod2)\big),
 \qquad w_i=1\ \text{if }4\mid i,\quad w_i=2\ \text{otherwise}.
$$
Each of eight lanes has sixteen sites and a single weight. Its sixteen residues modulo four before the shift have counts $(n_0,n_1,n_2,n_3)$. The choice of shift swaps the counts of 0 with 2 and of 1 with 3 together.

For $r\in\{0,1,2,3\}$ let $P_r$ be the exponential generating polynomial through degree 38 of the moments of $d^2-22+(d\bmod 2)$, for a uniform $-8\le d<8$ of residue $r$. The lane uses
$$
 \tfrac12\left(\prod_r P_r^{n_r}+\prod_r P_{(r+2)\bmod4}^{n_r}\right).
$$
There are $\binom{19}3=969$ histograms. Maximize the absolute value of each signed moment over these histograms. Multiply two copies of this upper sequence and six copies scaled by $2^k$ at order $k$, using binomial convolution. This bounds $|\mathbb E X^k|$ by $M_k$ because the lanes are independent in the comparison conditional on the original vector. The first moment vanishes. Combining the lane variance extrema yields
$$
 139776\le \mathbb E X^2\le199680.
$$
Indeed the conditional site variances before averaging the shift are 576, 336, 256 and 336. The variance of the lane's conditional mean adds $4(n_0-n_2)^2$. A lane therefore ranges from $16\cdot336$ to $16\cdot416+32^2$. The squared weights sum to 26 across lanes. The comparison retains the shift shared by all sites. The earlier separate upper bounds gave 266,240. The [moment calculation](lanes.py) and a [second calculation using exact mass functions](controls.py) agree. These are comparison moments. The Fourier error is still needed on the actual distribution.

## Centering the low penalties

For type zero then one use
$$
 a=(44000,78000),\qquad b=(31,72),\qquad u=(167,336).
$$
Here $b$ without a subscript for the column baseline denotes the low curvature. Put $H_c(x)=c[(x+a/(2c))_+^2-(a/(2c))^2]$. A replaced low cell pays $H_b(d)$ for its actual signed deviation $d$, bounded by $P(X)=aX+bX^2$ using monotonicity and $d\le X$. An omitted group costs zero. Shift the polynomial by $h=150000b$.

For order one the comparison gives $|\mathbb E(P-h)|\le b\max(150000-139776,199680-150000)$. For $2\le k\le10$ use
$$
 |\mathbb E(P-h)^k|
 \le \sum_{i=0}^k\binom ki a^{k-i}b^i M_{k+i}
     +(h+\lceil a^2/(4b)\rceil)^k .
$$
The floor $P\ge-a^2/(4b)$ controls the negative side. For even powers split at $P=h$. For odd powers use monotonicity for the upper bound and the floor for the lower bound. See [centeredPower and centeredFloor](Prices.lean).

For each group multiply the upper moment sequences conditional on the same original vector. Add $\epsilon(\sum_i(a_iL+b_iL^2+h_i))^{10}$ to the tenth moment, where $\epsilon=1.0001\cdot2^{-91}$ and $L=9408$ come from the earlier Fourier estimate. The smoothed tenth moment is nonnegative, so dropping the restricted-event indicator there preserves the upper bound. For any subset of whole eligible groups the cost is at most the sum of the offsets on all groups plus the sum of the positive parts of the centered group totals on eligible groups. This is [groupChoice](Prices.lean), taking a missing group's raw polynomial equal to its offset. Minkowski permits arbitrary dependence between groups. The offset sum is 5,745,600,000. The sum of rounded upper tenth norms is 8,165,623,392. Thus for a total low allowance of $42\cdot10^9$ and a deviation cap of 3,700 the uniform one-proposal loss on $G$ is at most
$$
 \left(\frac{8165623392}{42000000000-5745600000}\right)^{10}
 +1024\frac{M_{38}+\epsilon L^{38}}{3700^{38}} .
$$
The second summand uses $d\le X$ before smoothing. Neither estimate conditions on the later success of L1 or L2.

## Overlapping image columns

Block $b$ supplies groups of eight cells beginning at $8((414+10b+a)\bmod64)$ for output row $a$. For the 23 designated blocks at most four of their proposed cells meet any column, even counting every row before the selection. Use zero padding to four. Let $Z_j$ sum their positive deviations $z$. On the good event of the next paragraph,
$$
 \sum_{j<512}\big(a_t Z_j+u_t Z_j^2/4\big)
 \le \sum_{i=1}^{1008}(a_{t_i} z_i+u_{t_i}z_i^2)
 \le 97404360867.
$$
The first inequality is [fourPrices](Prices.lean). Equality on the left is possible for four identical deviations. Since $Z_j\le4\cdot2800$, it follows that $\sum Z_j^2<2133000000$. This is a simultaneous estimate at physical columns, including perfect dependence between blocks.

On each block's own good observations the selected images are jointly uniform or zero. Compare the uniform case with independent balanced digits within this block only, paying the factor $q/(q-99\cdot1280)$ for $q=2^{32}-99$. A zero block has zero positive charges. For an independent packed digit energy $X$ set $z=(X-4816)_+$ and
$$
 M_t(r)=\mathbb E\left[1_{z\le2800}
 \exp\left(\frac{r}{2\cdot10^9}(a_t z+u_t z^2)\right)\right].
$$
Use the [exact energy counts](../reference/prices.py) and the [outward-rounded exponential bounds](../exterior/cost.py). For $n$ selected images let $w$ be the smaller of $n$ and the number of available type-one images. The checked upper factors satisfy $\overline M_1\ge\overline M_0\ge1$. For the [listed rate and fee](budget.log) the certificate checks
$$
 \overline M_0^{8(n-w)}\overline M_1^{8w}
 \le 2^{-29}\exp(r\,\mathrm{fee}/(2\cdot10^9)).
$$
This holds for every eligible selection at the appropriate local observation. Sum the 23 fees. Add the 1,008 individual cutoff probabilities under the same digit comparison. The [earlier failure terms](../foldlaw/tails.py) for activation and rank cost less than $2^{-91}$ after transfer. Altogether the joint probability with $J$ of failing these image or rank tests is below $52839/10^{12}$. This proves the column estimate without making a shared conditional independence assumption.

## Extending the scalar table

The [signed-sum recurrence](../columns/argument.md#a-bound-indexed-by-variance) limits the number of **selected signs** to $12\cdot31=372$. Thus their variance is at most $372\cdot256$. The following step averages over supports and can use **more than 372 input positions** among the $12\cdot128$ available. The older support comparison stopped at 372 active inputs and reverted to a much larger price.

Regenerate and hash-check the integer tails. The [new table builder](scalar.py) first tightens the convex polygon by lowering alternate nodes, checking all 95,233 signed-variance constraints and all slopes afterward. Extend the polygon linearly at the last slope through 407. Only the auxiliary binomial comparison uses the extension. For $m$ active unit inputs the true number hit is still at most 372. The [without-replacement and rotation argument](../columns/argument.md#removing-the-support-conditioning) applies unchanged since the extended function is increasing and convex on the full auxiliary support $0,\ldots,m$. The proof uses its values as upper bounds and has no upper-range restriction on the auxiliary function. Keep the omitted cylinder mass charged at one per scalar. At zero active inputs the scalar tail vanishes. For an intermediate energy interpolate the adjacent integer active counts by convexity as before.

The [new prices](steps.txt) are monotone, below $S=512\cdot10^9$ through 104,000 energy, and rounded up to multiples of 50 in the input energy. For example at 100,000 the new price is 100,886,447,296, while the old capped price was $S$. Use $S$ outside the checked interval.

## Per-column proof and total

After restoring actual openings let $y$ denote the positive excess before restoring low and image deviations. The [opening bound](../excess/argument.md#one-event-for-all-240-cells) charges the common 441,000,000 squared noise once. [openingPlan](../retained/ChargesBySource.lean) with $k=3/2$ gives $\sum y_j^2\le V/2+(5/3)441000000\le2235000000$. Each inside excess is at most $\lfloor\sqrt{V/5}\rfloor+9520$ and each outside excess is at most $\lfloor\sqrt{V/2}\rfloor$.

Pad to two low and four image cells, with zero deviations on omitted entries. Let $d$ be the actual column energy minus its baseline. The two caps are $C_x=7400$ and $C_z=11200$. For the first integer of each price step, [dual](budget_check.py) supplies $\ell\ge s\ge0$ and $\ell\ge v\ge0$ such that
$$
 C(e)\le g_t+\ell d-(\ell-s)C_x-(\ell-v)C_z
 -2(s-a)^2/(4b)-4(v-a)^2/(4u)-\ell^2/(4\beta).
$$
Here $\beta=84$, $g_0=277703680$ and $g_1=721530448$. The right side increases throughout a price step. The last possible energies are 101,829 and 101,614. Apply the two tangents and complete the square in $y$ using [separateCaps](Prices.lean). The resulting bound on $C(e)$ is $g_t+\beta y^2$ plus the two sums of penalties. For $z\ge0$ the image penalty is exactly $az+uz^2$ by [imagePrice](Prices.lean).

Summing as in [columnSum](Prices.lean) gives
$$
 177690425600+42000000000+97404360867+84\cdot2235000000=504834786467.
$$
Divide by $S$ to bound one rejection on a good history. [freshAttempts](Prices.lean) checks the 4,096th power is at most $10^{-12}$. The fresh attempts are conditionally independent at that fixed history. The [first-passing comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) multiplies the uniform one-proposal rank, low and image bounds by 1.009. Charge the opening exception separately, once, since it holds at each fixed pre-point input. [The exact sum](budget.log) and [reachedBound](Prices.lean) yield the statement above. This leaves the large-score mass open. The [second bound](marginals.md) separates this difficulty into a response test and one bounded expectation per remaining block.
