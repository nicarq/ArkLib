# Averaging over a shared challenge tuple

Continue the [fixed-character calculation](argument.md). The numerical result depends on averaging **before** bounding the worst challenge patterns. A union over all Fourier monomials or an independence assumption across the 512 positions would give different estimates.

## One conditional mean bound per band

Fix the earlier labels. At a single position first condition only on the non-anchor challenges used in its shifts. For each sparse character, the counts bound the probability of nonzero character with exponent $w$. Write $a_w$ for these upper bounds. They hold uniformly in those conditioned challenges. After integration they also hold unconditionally, even if another position chooses different anchors.

On any challenge event of probability at least $2^{-b}$, each mass is at most $2^b a_w$ after normalization. To bound the conditional mean of the absolute character, fill a unit of mass in order of increasing $w$, each time taking the minimum of the remaining mass and $2^ba_w$. The score decreases as $\rho^w$. In the signed-anchor calculation give all remaining mass beyond 64 the score $\rho^{65}$. The repeated calculation counts all weights through 128. For even characters use the corresponding probability bound multiplied by $2^b$, capped at one. This bound holds for an event defined using **all** the challenges.

Average these conditional means with the Fourier coefficients and site probabilities of [the previous calculation](argument.md). This gives an upper bound $e_{r,b}$ on the conditional mean of the normalized error at order $r$ for each position. The code takes a componentwise maximum over the possible mask parities. For two anchors it includes two even masks.

For an actual fixed challenge tuple let $a_{jr}$ be the sum of absolute nontrivial character contributions at position $j$, normalized by $M^r$. For each positive $\theta$, let $G_j(\theta)$ be the [earlier Taylor bound](../selection/transition.md) using the reference moments plus $M^r a_{jr}$ at orders 1 through 4. It is affine and increasing in those four errors. The coefficient of the fourth uses the nonnegative remainder of the exponential from order four on. On every event of probability at least $2^{-b}$,
$$
 \mathbb E\left[\tfrac1{512}\sum_j G_j(\theta)\mid\text{event}\right]
 \le G(\theta,e_{1,b},\ldots,e_{4,b}).
$$
Consequently the event that the average strictly exceeds the right side has probability at most $2^{-b}$. Otherwise use that very event in the preceding inequality. [AkitaRank.exceptionalMass](Rank.lean) proves the finite step. One exponential parameter is chosen for each band and each tail goal before applying this argument.

On the passing tuples the actual **reference** exponential moment is bounded using
$$
 \mathbb E_x\exp\left(\theta\sum_jX_j\right)
 \le\prod_j G_j(\theta)
 \le \left(\tfrac1{512}\sum_j G_j(\theta)\right)^{512}.
$$
Only the first inequality uses independence across positions, after the tuple and labels are fixed and the earlier comparison law is in place. The second is deterministic AM–GM. We have not put a 512th power inside an average over candidate challenges. No high-order character estimate is needed. In particular there is no union factor of 512 or four.

## From the band to an honest failure event

For $U+T$ apply the [T3 group condition](../joint/argument.md) on the eligible earlier leaves. Within each of $c=2$ or $3$ groups require joint uniformity of the designated raw outputs, allowing fixed zero outputs. Arbitrary dependence between groups is allowed. Integrate T3 first and drop its test indicator from the remaining nonnegative expression. Then use the earlier joint comparison on labels and S3. Do not condition the free input law on a successful rank or nonce test.

For threshold $u$ the uniform one-draw estimate on a passing tuple in the comparison is
$$
 (2^{32}/q)^{32768}
 G(\theta,e_{1,b},\ldots,e_{4,b})^{512}
 e^{-\theta(u-9805824-86016)}
 \left[(2^{32}/q)^4 B_1(c\theta)^6 B_2(c\theta)^{18}\right]^{3072/c},
\quad B_i(t)=\tfrac1{32}\sum_{y=-16}^{15}e^{ity^2}.
$$
Here $i=1,2$ is a real integer weight. For $U$ alone omit the 86,016 shift and bracketed factor. Use the [directed arithmetic](../joint/tails.py) to obtain a power bound $2^{-k_b}$. A loose bound can always be capped at one at the level of the whole band by the unconditional band probability.

Take the first passing band in the ordered grid in [check.py](check.py). Good sets need not be nested. The probability of this band is at most $m_b=2^{-b_{\rm prev}}$, using $b_{\rm prev}=0$ at the start. This holds for each label, hence both in the comparison law and for every actual earlier tape. The joint uniform exceptional probability on the band is at most $m_b2^{-k_b}$. Charge the mass $2^{-232}$ of failing the last band in full.

For the [ideal scalar model](../joint/argument.md) the setup likelihood $L$ has tenth moment below 64. Since the candidate is fresh given any earlier tape and label, $\mathbb E[L^{10}\mathbf1_{\rm band}]\le64m_b$. See [AkitaRank.restrictedMoment](Rank.lean). Hölder on the intersection of the band and the tail gives
$$
 \Pr_{\rm ideal}[\text{band and tail}]
 \le m_b\min(1,2^{(6-9k_b)/10}).
$$
There is no assumption of conditional independence between the tail and this band. The extra $m_b^{1/10}$ comes from bounding the restricted likelihood moment **before** evaluating the tail. Round the local exponent down to an integer. Sum over bands and apply the 1.009 early multiplier and either 26 or 4,096 for L3 as justified in the [selection calculation](../joint/admission.md).

## Numerical results

The [saved certificate](bounds.json) gives exponents $b$ meaning strict upper bounds $2^{-b}$ on the corresponding ideal joint event. The columns use different selection multipliers. The last column permits selecting any of the 4,096 candidates for a union bound.

| Input law at each position | Event | Histogram, factor 26 | Without histogram, factor 4,096 |
|---|---|---:|---:|
| Two anchors with arbitrary shifts | $U>11000000$ | 214 | 206 |
| Same | $U+T>22200000$, two groups | 209 | 201 |
| Same | $U+T>22250000$, three groups | 184 | 176 |
| One input with seven unit copies | $U>11000000$ | 171 | 164 |
| Same | $U+T>22200000$, two groups | 172 | 165 |
| Same | $U+T>22250000$, three groups | 172 | 165 |
| One input with eight unit copies | $U>11000000$ | 179 | 171 |
| Same | $U+T>22200000$, two groups | 179 | 172 |
| Same | $U+T>22250000$, three groups | 180 | 172 |

For each applicable result use the [earlier high-digit test](../joint/argument.md) on the response Gram matrix with $D_0+25F+300L_{\rm op}\le1100000000$. The probability of exceeding this raw budget on that test is at most $e^{-150}$ per draw at every actual fixed source, hence below $2^{-200}$ with either selection multiplier. No change of measure is needed for this part. With $U\le11000000$, the high digits cost at most 1,300,000. Charge $P\le650000$ for two groups or $P\le600000$ for three, and $C\le49152$. The total input energy at L4 is at most 24,200,000. Alternatively use a direct bound on the combined residual $H+P+C$ of 2,000,000 or 1,950,000 respectively and skip the separate $U$ and Gram tests.

The [L4 admission calculation](../extension/notes.md) now gives failure probability per nonce at most $971/1000$. In the applicable columns use the weakest pair of exponents 171 and 172. The [rational check](check.py) verifies
$$
 2^{-171}+2^{-172}+2^{-192}+2^{-200}+(971/1000)^{4096}+2^{-237}<2^{-170}.
$$
The $2^{-192}$ term is available for the separate-row alternative in [small.md](small.md). The $2^{-237}$ term is applicable only to L3 paths covered by the histogram. Without that assumption this calculation bounds only the L4 contribution, leaving L3 exhaustion uncharged. No estimate here pays for arbitrary failures of the input-law, rank or residual tests.
