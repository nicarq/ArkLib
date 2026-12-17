# Concentration of the four partials and the low plane

[Setup argument](rank.md) · [rational code](ten.py) · [statement](argument.md)

## Keeping five sources per position

After the odd-slot comparison vary the T1 raw products of rows 16–59, on even slots 32–118. The early unit inputs make these products independent uniform. This variation preserves the first F0 seed, S1, later T1 products, the replacement variables, the compression maps and any direct fourth-slice or opening product remaining from [the rank argument](rank.md). None of the four rows reads an ordinary quotient. Compare the digits of these T1 products to independent balanced digits at a single cost $(2^{32}/q)^{44\cdot2048}<1.003$ by injectivity.

The changing range starts at S2 block 17 column 448 and ends just before block 22 column 960. For each relevant response position $j$ take blocks 18–22 if $j<448$, and 17–21 otherwise. These give five independent inputs before the L2 response. Hold unused inputs fixed. In each eight-column tile choose one complete triple as in [the two-row proof](../zrows/partials.md). In the one-degenerate-coordinate case select the compatible low vertex in 32 tiles as there, using width 16 when a low axis is lost. [Enumeration](test_ten.py) checks all four rows. No relevant position is used twice. Condition on the other digit strings. Rows are independent in this comparison at fixed translations, coins and endpoint. In particular no independence between low, middle and high digits of a triple is used.

The low coset bound and [two-difference determinant argument](../zrows/partials.md#a-bound-uniform-over-directions) apply with five inputs by conditioning on all but one for the low projection bound. Let $p=64\cdot64\cdot6\cdot2^{24}/Q$ on regular endpoints, or half this with one axis lost, for each specified loss and Boolean value. Except on bottom-axis mass $p$, every directional collision probability in every tile and lane pair is at most $2^{-11}$. Use at most 64 pairs even when evaluating a subset of the four rows. The test refers to the **law** with the five inputs replaced in each chosen tile, given its translation.

On failure use the [carry record proof](../midrows/carries.md#a-second-estimate-for-bad-bottom-axes). For each of the two sets of five challenges require $r$ isolated offsets among 0, 1, 2 and 3. The available offsets may differ in the two sets. For a nonzero direction select a lane with nonzero coordinate. In that lane change just one input for each of the $r$ offsets. The proof fixes untargeted inputs and records any untargeted companion of a selected input in a signed sum-and-difference pair. Record the first carry of each selected output. This fixes the other lane and the middle and high contributions. Given the direction's value, the nonzero weight of the low vertex determines the targeted low coordinates in their basis. With the carries these recover the selected inputs. The fraction of choices per selected offset is at most $73/256$, including when both members of a pair were selected. Thus $r=4,3,2$ give respectively $a=7,5,3$ initial collision bits. The good-bottom case gives $a=11$.

For a specified set $J$ of missing offsets count the weight-31 supports for which no cyclic four-window of residues modulo 64 contains exactly one point at an offset in $J$. Each residue has multiplicity 0, 1 or 2, with two ways to have one point. [The recurrence](windows.py) checks wrap windows without counting their sites again. If the count is $N_J$, the probability of at least $u$ missing offsets in either set of challenges is at most
$$
 2\sum_{|J|=u}(N_J/2^{98})^5.
$$
Only the five one-draw challenges within a set must be independent. The two sets overlap. The [integer counts](windows.json) give upper bounds $2^{-37},2^{-53},2^{-99}$ respectively for $u=1,2,3$. These are bounds before any successful nonce is selected.

## Pricing the bottom failures

The determinant estimate holds for each fixed earlier setup, coin tuple and translation. With fewer than two isolated offsets and failing bottom axes, directly charge $1.009\,2^{-99}(p_{\rm reg}+18p_{\rm lost}/Q)$ before choosing any L3 candidate. This avoids multiplying that exception by a large exponential moment. The test uses only the fixed challenge supports, the chosen axes, and the translations obtained by subtracting the selected five contributions from the response. On the original tape it is determined by S2 and earlier coins. It is preserved by the old integrations and by the short image leaves, which retain the four inputs and all early T1 data needed to compute these translations. For example, the upper leaves keep all slots below 128. The odd-slot substitution preserves the translations because the needed suffix uses only the reduced products. No probability of a postselection support pattern is assumed. When a response would overflow use its integer sum with the three balanced digits defined modulo 4096 as in the [earlier extension](../zrows/argument.md). The extension agrees on successful draws.

Take a regular class of mass at most $m$. With one specified degeneracy integrate the remaining eight coordinates using $m=1$, then pay $18/Q\le2^{-123}$ outside. Put $d=6$ on regular endpoints and 5 for one lost axis. Apply the [Fourier recurrence](../images/partial.md#a-mixing-lemma-with-distinct-input-laws) $N_{j,k}^{(a)}$ at initial collision $2^{-a}$. For a projected group of $k=8,4,2,1$ physical scalars its chi-square score integral is bounded by
$$
 S_k=\lambda(q^k-1)\left(\frac{Q-1}{Q-2}\right)^{j+1}N_{j,1}^{(a)},\qquad
 j=d-\mathbf1_{k<8}.
$$
The full pair uses the line calculation, with one redundant ratio factor allowed. A smaller group uses one free upper axis for the scale and discards the other face. Each nontrivial projected character lifts to a nonzero direction. The score estimate is uniform at fixed good or failing bottom values satisfying the corresponding collision bound. Integrating over bottom coordinates and challenge choices gives the following rows. These are upper bounds on intersections, and do not assume that the endpoint class is independent of the scores.

| Part | $a$ | $\lambda$ | Mass allowance $b$ |
|---|---:|---:|---:|
| Passing bottom | 11 | 1 | $m$ |
| Failing, four isolated | 7 | $p$ | $\min(m,p)$ |
| Failing, minimum three | 5 | $p2^{-37}$ | $\min(m,p2^{-37})$ |
| Failing, minimum two | 3 | $p2^{-53}$ | $\min(m,p2^{-53})$ |

## A smaller moment when the score is small

Let $n=2,3,4$ be the number of added rows, $g=128/k$ the number of groups in one row, and $M_1$ the [centered full-grid bound](../nine/arithmetic.md#centering-and-caps). For one group let $A_i(s)$ be the product of its individual uniform grid majorants at tilt $s$, including the field density cost. Each factor is at least one by centering the grid. Their product across a row is $M_1(s)$. The weights in an individual physical lane pair need not be balanced. Indices $l+16j$ have a common residue modulo four. Four pairs have weight sum 8 and twelve have weight sum 16. This corrects the per-pair description in [the earlier proof](../zrows/partials.md#combining-dependent-pairs). Its product identity over an entire row still holds. Each row-11 half has the same weight inventory.

At a fixed label let $D_i$ be the group's chi-square divergence and $D$ their arithmetic mean across all $ng$ groups. Denote the group likelihood relative to uniform by $f_i$ and its centered exponential at $gt$ by $Y_i$. Hölder within each row and independence across the reference rows give the product of $(\mathbb E f_i Y_i)^{1/g}$. The bound
$$
 (\mathbb E f_iY_i)^n\le(1+D_i)A_i(ngt)
$$
follows from Hölder and interpolation between first and second moments of $f_i$. See [the finite fourth-power lemma](Four.lean) for $n=4$. By AM–GM the product is at most $W(1+D)$ where $W=M_1(ngt)^{1/g}$. Its integral is at most $W(b+S_k)$.

For small $D$ write $f_i=1+(f_i-1)$. Cauchy–Schwarz gives
$$
 \mathbb E f_iY_i\le A_i(gt)+\sqrt{D_i A_i(2gt)}
 \le A_i(gt)(1+C\sqrt{D_i}),\qquad C=M_1(2gt)^{2/(3g)}.
$$
Indeed the weight-two scalar grid majorant dominates the weight-one majorant by convexity. There are 96 weight-two occurrences in $M_1$, so the square root of any product of $k$ factors costs at most exponent $k/192=2/(3g)$. By AM–GM and concavity of square root the total is bounded by $U(1+C\sqrt D)^n$ with $U=M_1(gt)^{n/g}$. On $D\le1$ bound powers of $\sqrt D$ from degree two onward by $D$. The integral is at most
$$
 U\left[b+nC\sqrt{b S_k}+\left((1+C)^n-1-nC\right)S_k\right].
$$
On $D>1$ use $2WS_k$ or recompute at the next group size with mass at most $S_k$. The smaller-group score bound is valid on any subset by nonnegativity. [The recursion](ten.py) also allows skipping a group size and using the deterministic cap $b\exp(nt(344960-115248))$. Take minima between complete upper bounds. Add the four contributions, multiply by 1.003, divide by $m$ and cap again at the deterministic maximum. Multiplication by $m$ recovers a bound on the original integral. This division is a convenient accounting operation and never asserts a conditional law.

## Two further savings

**The low response.** For a centered position score $X$ normalized by $38192$, let $V$ be its [modulo-16 majorant](../single/argument.md#1-a-heavy-tail-bound-using-only-the-low-four-bits). Given a parity pattern the lower residues are independent in each parity class. Taking $H=0.55$ and $L=164$ gives $\mathbb E e^{L(V-H)}<5.64\cdot10^{-7}$ by enumeration of the two eight-element parity classes for each weight. At a positive normalized tilt $x<L$, let $T_3$ denote the cubic exponential Taylor polynomial. On $X\le H$ use
$$
 e^{xX}\le T_3(xX)+X^4(e^{xH}-T_3(xH))/H^4
$$
by monotonicity of the integral remainder after division by $X^4$. Above $H$ the polynomial is increasing and already attains $e^{xH}$. As in the earlier quadratic argument the additional expectation costs at most $(3/8)x e^{xH}\mathbb E e^{L(V-H)}/(L-x)$. This uses $y e^{-y}\le1/e$ with $y=(L-x)(X-H)$. All moment coefficients are positive. Apply the earlier conditional-mean errors and the [common two-tilt band test](../trio/argument.md#a-common-challenge-band). For each band and tilt choose the smaller certified formula in advance. For signed gap classes the quadratic version also allows this new cap. The candidate band bounds remain uniform in all earlier labels.

**Row 11.** The fixed family supplies all 256 fresh B2 coordinates after the [observable substitution](../nine/condition.md). Use four fair bits per lane at each of 64 positions. This improvement requires that full hypothesis. The [four-face argument](../nine/argument.md#mixing-the-direct-bits-at-one-common-endpoint) has just one common test with four initial collision bits. Its integral $S_{11}=(Q-1)((Q-1)/(Q-2))^9N_{4,4}^{(4)}$ is below $2^{-92}$. The strong and pointwise scalar failures cost $256S_{11}<2^{-84}$ and $4\cdot64^2(q-1)^2S_{11}/(Q-1)<2^{-142}$ respectively. Require scalar chi-square at most $1/8$ on the remaining regular endpoints, costing at most $32(q-1)S_{11}/(Q-1)<2^{-183}$ as a direct exception. The [scalar half moment](../midrows/carries.md#less-waste-on-exceptional-scalar-projections) includes the compression leakage term. Row 8 retains its own $1/8$ scalar test with failure allowance $2^{-154}$. Use a deterministic maximum on that failure. The one-axis class uses the earlier two surviving side rows and three maxima.
