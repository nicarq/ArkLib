# Integrating the L2 response and opening point

## Statement

Use the [direct fp32 schedule](../refs/schedule-catalog.tsv#L94), the [corrected digit radices](../reference/model.py), the [ideal experiment](../shifts/argument.md#experiment) and the [stream law](../refs/stream.rs#L10). Fix any admitted honest root and ordinary query independently of the setup and prover coins. At a reached prefix just before the L2 nonce search fix the physical input $S_2$ and the setup, including every reused address. The 300 L2 inner images $T_2$ are [functions of these inputs](../moving/source.hpp#L8). New ideal labels give fresh independent outputs. Extend unused future draws through any early stop.

Let $J$ mean reaching L3, $F$ exhausting the 4,096 L3 coefficient attempts and $I$ reaching the L2 search. The calculation below proves, subject to the stated experiment and earlier column and point bounds,
$$
 \Pr[J\land F\mid\text{prefix}]\le\Lambda(S_2,T_2),\qquad
 \Pr[J\land F]\le\mathbb E[1_I\Lambda(S_2,T_2)] .
$$
The first expression applies to reached prefixes and the second extends the cost by zero on $I^c$. No law of $S_2$ is substituted. For each prefix use any of the choices below made from the prefix alone. A missing certificate can always return 1. All calculations are local to this analysis.

## Column layout

Take the [integer price table](../columns/table.txt), its [proof](../columns/argument.md#the-scalar-table) and scale $S=512\cdot10^9$. At capacity $e$ use $C(e)$ rounded up to the next multiple of 50 and capped at $S$ beyond the table. The one-attempt L3 rejection probability at a fixed history is at most $\min(1,\sum_j C(E_j)/S)$, with $E_j$ the sum of squared physical entries in column $j<512$. This bound already integrates over the L3 masks.

Use the [physical layout](../columns/argument.md#what-remains-in-a-column). For a proposal at L2, stack positions $r,r+512$ for $r<512$. Write $L_r,M_r,H_r$ for the two cells' combined low, middle and high energies after packing. Set $w_i=1$ for $4\mid i$ and $w_i=2$ otherwise within each cell. The squared packing identity gives mass 224 per cell, 448 per pair and maximum pair energy $K=448\cdot64=28672$ per plane on a pass. The pair in column $j$ for plane $\delta=0,1,2$ is $r_\delta=171(j-\delta)\bmod512$, since $3\cdot171=513$. Below, $L,M,H$ used together always mean the three pairs at one column.

The fixed part $c$ sums the exact $T_2$ energies in slots 3312 through 5711 congruent to $j$ modulo 512. Add 224 for $80\le j<272$ to cover the binary cells, including the part depending on the opening. The padding vanishes. For $j<240$ add the partial-opening charge below for slot $3072+j$. With opening deviation $D$ this gives $E_j\le c+L+M+H+D$.

## A fresh L2 proposal

In each of 30 independent blocks, draw the support from the first $2^{98}$ colex ranks of the weight-31 subsets of 128 positions. Conditional on all supports, the 930 selected signs are independent and fair. Every position uses these same signs.

Let $A$ have the 3,840 columns obtained from all signed negacyclic shifts of the input pair, one column per block and shift, before restricting to the selected set $B$. The integer response is $z=A_B\varepsilon$, with $|z_i|\le930\cdot16<q/2$ for $q=2^{32}-99$. For all proposals extend the two lower digits by
$$
 x_i=((z_i+8)\bmod16)-8,\qquad
 y_i=(((z_i-x_i)/16+8)\bmod16)-8 .
$$
Thus $L$ and $M$ are weighted sums of $x_i^2,y_i^2$. A passing draw has $z_i=x_i+16y_i+256h_i$ with $h_i$ also in $[-8,7]$. All expectations below refer to unselected draws. We only require the energy inequalities on a pass.

## Sampling without replacement

The [layer calculation](Layers.lean) proves a product bound from the elementary symmetric sums. For nonnegative $f_j$ on $n>0$ sites and a uniformly chosen $k$-subset $U$,
$$
 \mathbb E\prod_{j\in U} f_j
 \le \left(\frac{\sum_j f_j}{n}\right)^k
 \le \exp\left(-\frac{k}{n}\sum_j(1-f_j)\right).
$$
The first step sums the pairwise opposite ordering of $f_i$ and the elementary sum omitting site $i$, then iterates the consecutive-degree inequality. We use $f_j=|\cos(\pi a_j/128)|$ for integer phases.

For a colex prefix of length $R$, take the largest $n$ with $\binom nk\le R$. Its first layer is a uniform $k$-subset of $[0,n)$. In the remaining ranks fix shift $n$, subtract $\binom nk$ and continue at $k-1$. This gives 30 layers with weights $\pi_{nk}=\binom nk/2^{98}$ and some forced sites. Dropping forced factors increases the absolute product. The [enumeration](verify.py) checks each one-site inclusion probability is at most $1/4$ and each two-site inclusion at most $1/16$ by counting completions separately in each layer. Different blocks obey the same pair bound by independence.

### Keeping all the layers

In one block put $t=\sum_{j<114}(1-f_j)$. Put $v=0$ in general. When the 12 extra sites have total loss at most 3.6 we may use $v=\sum_{114\le j<126}(1-f_j)$. Then
$$
 \mathbb E_B\prod_{j\in B} f_j\le e^{-.239t-.190v}.
$$
To prove it, normalize by multiplying through by $e^{.239t+.190v}$. Reserve weight .88 from the first layer $(126,31)$ with $31/126\ge.246$. This contributes at most $.88 e^{-.007t-.049v}$. Every remaining layer with $n\ge114$ has $k/n\ge.239$ and contributes at most its mass times $e^{.190v}$.

For $n<114$ the extra exponent $m=.239t-(k/n)\sum_{j<n}(1-f_j)$ is bounded by both $.239t$ and
$$
 a_{nk}=.239(114-n)+\max(0,.239n-k).
$$
Indeed each missing site loses at most one and the first $n$ sites lose at most $n$. The inequality $1-e^{-m}\le m$ gives $e^m\le 1+.239t e^{a_{nk}}$. Exact enumeration gives
$$
 \sum_{n<114}\pi_{nk}\cdot .239(11/4)^{\lceil a_{nk}\rceil}
 <.000142<1/6000 .
$$
Here $e<11/4$. The full normalized expectation is therefore at most
$$
 .88e^{-.007t-.049v}+(.12+t/6000)e^{.190v}\le1 .
$$
For the last step $0\le t\le114$, $0\le v\le3.6$. The first exponential saves at least $t/400$ from $e^{-.049v}$ and $e^{.190v}\le4$. Convexity bounds the rest by the two endpoint values of $.88e^{-.049v}+.12e^{.190v}$. The value at zero is 1 and the other is strictly below 1 by rational Taylor bounds. See [layerLoss, leadingLayer and allLayers](Layers.lean) and the [endpoint checks](verify.py). This step removes the earlier charge $1-(\sum_{n\ge114}\pi_{nk})^{30}$ entirely.

## Raw quadratic forms

For a pair write $W=\operatorname{diag}(w)$, $G=A^TWA$, $Q=z^TWz$ and $Z=Q-\operatorname{tr}G_{BB}$. Given $B$, cross terms in the sign expansion have mean zero. In their square only matching unordered pairs survive. Thus
$$
 \mathbb E[Z\mid B]=0,\quad
 \mathbb E[Z^2\mid B]=2\sum_{i\ne j\in B}G_{ij}^2,\quad
 \mathbb E Z^2\le V=\lceil\operatorname{tr}(G^2)/8\rceil .
$$
For block $b$ let $u_{bg}$ sum squared inputs of both cells in coefficient class $g\bmod4$. Each shifted column loses one class from twice the unweighted sum. Therefore
$$
 \operatorname{tr}G_{BB}\le T=31\sum_b(2\sum_g u_{bg}-\min_g u_{bg}).
$$

[aggregatePair](../upper/UpperDigits.lean) gives $126976H\le3Q+37531648$. Round $(3T+37531648)/126976$ up for the high center $h$. Then $H-h\le 3Z/126976$ with second-moment bound $v_h=\lceil9V/126976^2\rceil$ for that proxy. If the center reaches $K$, use center $K$ and zero proxy.

For a first middle option take $d=1,\ldots,7$, $a=(2d+1)/(512d)$ and $b=d^2-a(16d-8)^2$. The scalar inequality $y^2\le az^2+b$ holds for every allowed triple, [checked exhaustively](verify.py). The line joins the lower squared-input thresholds for $|y|=d,d+1$. Thus $M-\lceil aT+448b\rceil\le aZ$ with proxy second moment at most $\lceil a^2 V\rceil$. Use the smallest center among those lines and the deterministic cap $K$, breaking ties by the second moment. This needs no uniformity of the middle digits.

## Joint residue moments

The second middle option and the low bound use two functions on residues modulo 256. At each scalar, condition on the support. The parity $p=z_i\bmod 2$ is fixed because both signs are odd. On the 128-point grid of that parity put
$$
 f(z)=x(z)^2-(22-p),\qquad g(z)=y(z)^2-43/2.
$$
Use characters $\chi_k(z)=\exp(\pi\mathrm i k z/128)$, $0\le k<128$, with normalized coefficients on the grid. Frequencies $k$ and $128-k$ are conjugate up to $(-1)^p$ in both the character and coefficient. In magnitudes we can use signed representatives. For phase cancellation in first moments retain both signs.

The [interval calculations](verify.py) give these bounds for either parity.

* The constant terms vanish. The uniform mean squares are 420 or 336 for $f$ and $1513/4$ for $g$. The pointwise squared caps are 1764 and 1807.
* $f$ has period eight grid steps. Its nonzero frequencies are among $16a$ for $1\le a\le7$, of magnitudes at most $14,4,3,2,3,4,14$. The sum of magnitudes is at most 42. On the even grid the first four signed coefficients are $-(8+4\sqrt2),4,-(8-4\sqrt2),2$ with reflection for the rest. On the odd grid the sum is below 33.
* For $g$ the combined magnitudes at $\pm1$ and $\pm2$ are at most 27 and 7. Absolute mass above frequency two is at most 30. Absolute mass above frequency one is at most 37. Total mass is at most 63. Twice the real part of the coefficient at 1 is at most $-26$.

These are facts about functions on grids. For the actual responses the joint expectation on rows $a,b$ of the same full rotation matrix, possibly from different pairs, uses
$$
 \mathbb E_\varepsilon[\chi_k(z_a)\chi_l(z_b)\mid B]
 =\prod_{j\in B}\cos(\pi(k a_j+l b_j)/128).
$$
This follows by [factoring the finite sum over signs](Charge.lean). The support changes both parities. Use the uniform coefficient bounds before averaging the absolute product over supports. For products of two functions of the same scalar, convolution bounds the absolute coefficient sum by the product of the two masses. The same argument works on odd grids since reducing a frequency by 128 only changes a sign. We retain the negative first-order contribution below.

### Rotations

[rotations.cpp](rotations.cpp) computes the moments using one row at position zero and the other at lag $d$. Translating both by $h$ rotates the 128 shift positions in every block together. Crossing the negacyclic boundary reverses the common sign of both coefficients at a site, with an additional possible global sign per row. Absolute cosines are unchanged under the common change. A global row sign permutes the two frequency signs in the bounds. Inner products are squared.

For each nonnegative cost over shifts, sum first across blocks. To bound the sum over the first 114 sites under any rotation, delete the heaviest circular gap of 14 positions. Denote the retained minimum by $R_{114}$ and similarly use a gap of two for $R_{126}$. With eight bins of 16 positions, deleting the two heaviest **adjacent** bins in total covers any 14-position gap, losing extra nonnegative terms. The worst deletion can be chosen separately for each bound.

At lag $d$ the summed pair weight $\sum_h w_h w_{h+d}$ is 416 for $4\mid d$ and 384 otherwise. For one cell against itself use lags 0 and 64 once and 1 to 63 twice by swapping the pair. For two different cells in a square use all 128 lags twice. For the low by middle product use the four ordered cell choices and 128 lags once each, with the low pair at $r_{\rm middle}+171\bmod512$. The same lag sum of squared inner products computes $\operatorname{tr}(G^2)$ by expanding over output rows.

### Low digits

For the low pair let $X=\sum_i w_i f(z_i)$. Then $L-9856\le X$. For one row with retained odd count $h=R_{114}(1_{a_j\ \mathrm{odd}})$, every nonzero low frequency has absolute sign expectation after support averaging bounded by $e^{-.018h}$, since each odd site loses at least .076 and $.239\cdot.076>.018$. Thus the absolute mean costs at most $42e^{-.018h}$ and the diagonal square costs at most $\min(1764,420+1764e^{-.018h})$.

For a pair of rows take $h$ to be the smallest retained odd count among $a,b,a+b$. Divide the two frequency indices in $1,\ldots,7$ by their largest common power of two. The resulting combination modulo two is one of those three rows, and at its odd sites the original combination is nonzero modulo eight. This gives $1764e^{-.018h}$ for the absolute cross term. When $h<720$ the program also sums all 49 frequency costs. For each combination modulo eight it uses loss lower bounds
$$
 (0,76,292,617,1000,617,292,76)/1000
$$
and the adjacent-bin deletion. Either upper bound may be used. Sum with the orbit weights to obtain bounds $V_L$ on $\mathbb E X^2$ and $A_L$ on $|\mathbb E X|$. A separate deterministic choice uses $L\le K$ with zero proxy.

### Middle digits and the mixed term

Write $\|u\|_{128}=\min_{r\in\mathbb Z}|u-128r|$. For $d=\|u\|_{128}$ the loss $1-|\cos(\pi u/128)|$ is at least $d^2/4096$. For $d\le32,48,64$, respectively, it is also at least $285,266,244$ times $d^2/10^6$. These [finite checks](verify.py) include both endpoints.

For two middle rows with $|k|,|l|\in\{1,2\}$ evaluate both relative signs. The magnitudes of the two frequency signs are equal, so each combination of absolute indices costs half the product of the combined coefficient bounds times the sum of the two attenuations. Use $d_j^2=(k a_j\pm l b_j)^2$ since the maximum is 64. Use the corresponding loss factor above and $.239R_{114}(d^2)$ in the exponent. For $|k|=|l|=1$ each loss is at most .3. The full support lemma allows $.190R_{126}(d^2)+.049R_{114}(d^2)$ at the same loss factor.

For a frequency above two on the first row, cancel the second frequency without enumerating it. Within each bin pair sites $j,j'$ with equal nonzero $|b|$, so $b_j=\eta b_{j'}$ for $\eta=\pm1$. The triangle inequality on residues and [foldPair](Charge.lean) give
$$
 \|k(a_j-\eta a_{j'})\|_{128}^2
 \le 2\left(\|ka_j+lb_j\|_{128}^2+
            \|ka_{j'}+lb_{j'}\|_{128}^2\right).
$$
A site with zero partner contributes twice its own squared distance. Unpaired nonzero partners contribute zero. Sum the left costs within bins, delete a worst adjacent pair and minimize over $3\le k\le64$. Calling the result $D_*$ gives an attenuation bound $e^{-.239D_*/8192}$. This argument survives a common sign change at any site, since the matching sign changes with it. Charge $30\cdot63$ times this bound in each direction, allowing double counting when both indices are large. Cap the whole cross term at 1807. For a low by middle term use the same elimination in the low direction with $k\in\{16,32,48,64\}$ and multiplier $42\cdot63$.

For a single middle row put $D_s=\min_{s\le k\le64}R_{114}(\|ka\|_{128}^2)$. Its diagonal square costs at most $\min(1807,379+3969e^{-.239D_1/4096})$. For the mean, at frequency one all cosines are positive since $|a_j|\le16$. The checked bound $\cos(\pi a_j/128)\ge(.99969)^{a_j^2}$ and Jensen's inequality give
$$
 \mathbb E_B\prod_{j\in B}\cos(\pi a_j/128)
 \ge (.99969)^{\mathbb E_B\sum_{j\in B}a_j^2}
 \ge (.99969)^{\lceil\sum_j a_j^2/4\rceil}.
$$
The last step uses the one-site probability. Thus $-\mathbb E g(z_a)$ is at least 26 times this last power minus $37e^{-.239D_2/4096}$. Sum these signed savings with their weights before rounding down and taking the positive part $\gamma$.

Let $Y=M-9632$. The calculation bounds $\mathbb E Y^2\le V_M$, $\mathbb E XY\le V_{LM}$ and $\gamma\mathbb E Y\le-\gamma^2$, including the case $\gamma=0$. Choose center $9632-\gamma$ and proxy $Y+\gamma$. Its second moment is at most $V_M-\gamma^2$. The joint second moment with the low proxy satisfies
$$
 \mathbb E(X+Y+\gamma)^2\le V_L+V_M-\gamma^2+
 2\min\left(V_{LM}+\gamma A_L,\sqrt{V_L(V_M-\gamma^2)}\right).
$$
See [centerSaving](Charge.lean) for the first alternative. The second follows by Cauchy–Schwarz and also works for the raw middle proxy. These prices preserve dependence across planes and rows.

## One shared opening point

Follow the [earlier block projection](../excess/argument.md#charges-before-the-point). For each partial-opening cell add its rounded center to $c$. Charge constant coordinates exactly and remaining unprojected coordinates at their caps. Let $P$ be the selected independent columns of the block, certified before the point is drawn. For the digit plane in this column put $D=\sum_{i\in P} w_i(d_i^2-43/2)$. Then $|D|\le9520$. The point is one common vector of ten field coordinates for all 240 cells. It is independent of the L2 proposal in the extended experiment. We use only one-cell moments. If $P$ is empty, take $D=0$. The archived-point comparison instead uses the actual opening energies and $D=0$.

For $P\ne\varnothing$ use the [single-block character comparison](../excess/argument.md#the-shared-point) with $\epsilon=9/q^4$, the [digit Fourier bound](../excess/argument.md#the-digit-spectrum) of 1200, and $r=(2^{32}/q)^{128}$. Each power $D^m$ costs at most $\epsilon(224\cdot1200)^m$ against the uniform projected field law. For the first moment each uniform field coordinate loses 99 of the $2^{32}$ possible strings. Hence
$$
 |\mathbb E D|\le 224\cdot64\cdot99/2^{32}+\epsilon(224\cdot1200)<.001.
$$
For nonnegative even powers the injective comparison with independent strings costs density factor $r$. In that comparison the mean vanishes and each digit square has variance $1513/4$. With $U=\lceil(1513/4)\sum_{i\in P}w_i^2\rceil+1$,
$$
 \mathbb E D^2\le U,\qquad
 \mathbb E D^{12}\le r N_{12}+\epsilon(224\cdot1200)^{12}.
$$
Indeed $(r-1)157352+\epsilon(224\cdot1200)^2<1$. The [full-cell moment](../excess/opening.py) $N_{12}$ includes all 128 independent digits. Adding the omitted independent centered terms increases the twelfth moment by conditional Jensen. This step only uses the independent comparison law.

Take $\kappa=1600$ with a nonempty projection, and zero when $D=0$. For a positive cutoff the [clippedMoment inequality](Charge.lean) gives
$$
 \mathbb E(D-\kappa)_+^2\le
 \frac{5^{10}}{6^{12}\kappa^{10}}\mathbb E D^{12}<7 .
$$
No union over 240 tail events is required.

## Paying for column energy

For each column let $l,m,h$ be the chosen low, middle and high centers. Write $A$ for the low plus middle proxy with $\mathbb E A^2\le v$ and $R$ for the high proxy with $\mathbb E R^2\le v_h$. On a pass,
$$
 L+M-l-m\le\min(A,2K-l-m),\qquad H-h\le R.
$$
Put $u=c+l+m+h$ and $t=2K-l-m+\kappa$. The [split inequality](Charge.lean) uses
$$
 X=(L+M-l-m+\min(D,\kappa))_+,\qquad
 Y=R_++(D-\kappa)_+ .
$$
On a pass $E_j-u\le X+Y$, $X\le t$ and $X^2\le(A+D)^2$. Use the latter square as the penalty on the full proposal space, so we need no independence after restricting to passing draws. With a projection the moment bounds are
$$
 \mathbb E(A+D)^2\le v+U+2\sqrt v/1000,\qquad
 \mathbb E Y^2\le(\sqrt{v_h}+\sqrt7)^2.
$$
The first uses independence before selection and the small point mean. The second uses Cauchy–Schwarz. With no projection the two bounds are $v,v_h$. Round up to $V_X,V_Y$ as in [condition.py](condition.py).

For $d=96$ or 220 choose $a=C(u+1250)$. At every higher price interval starting at integer $e$ with $g=e-u>0$, use the lower bound for $X^2+dY^2$ under $X+Y\ge g$,
$$
 b_{\min}(g)=
 \begin{cases}
 dg^2/(d+1)&dg\le(d+1)t,\\
 t^2+d(g-t)^2&dg>(d+1)t .
 \end{cases}
$$
[interiorPrice and edgePrice](Charge.lean) prove both cases. The [implementation](condition.py) takes the largest ceiling of $(C(e)-a)/b_{\min}(g)$ and zero as slope $b$. An interval ending at a multiple of 50 starts 49 units earlier. Only intervals up to $c+3K+9520$ are needed, with the 9520 dropped if $D=0$. The last table price is already $S$. Thus on every pass
$$
 C(E_j)\le a+b\left((A+D)^2+dY^2\right).
$$

Choose one option per column before any L2 proposal. Let $a_*=\sum_j a_j$ and $p_*=\sum_j b_j(V_{X,j}+d_j V_{Y,j})$. The [meanPenalty inequality](Charge.lean) bounds the probability that a fresh proposal passes and its total price reaches $.995S$ by
$$
 p=\min\left(1,\frac{p_*}{.995S-a_*}\right)
$$
when the denominator is positive, or 1 otherwise. Indeed each nonnegative penalty has its stated unconditional expectation and the crossing requires the indicated sum. Dependence between columns is allowed. The search minimizes $p_*+s a_*$ for a succession of trial ratios $s$. Every returned choice yields a valid upper bound even if a smaller one exists.

## First passing proposal and L3 attempts

The [one-draw L2 rejection bound](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) is at most .0047198061 on each admitted input. Extend all unused proposals and the one shared point independently of earlier stops. Previous failed L2 attempts depend on the prefix and their own draws. They reveal no information about the next proposal or the shared point used to bound it. Equivalently, first apply the geometric sum at a fixed point and then average its one-draw cost. The probability of selecting a high-price response is at most $(1000/995)p$ by [retry](Charge.lean). A cap on attempts can only reduce this joint event. At a reached lower-price history fresh L3 attempts have exhaustion probability at most $.995^{4096}$. Thus
$$
 \boxed{\Lambda(S_2,T_2)=
 \min\left(1,\frac{1000}{995}p+(.995)^{4096}\right).}
$$
This bound prices all response and point terms directly. The earlier additive allowance from [the residual event](../upper/README.md) is not used. The unresolved expectation includes the actual correlations between the earlier nonce searches, the packed input and its images under repeated setup addresses.
