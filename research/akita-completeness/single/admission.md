# L4 retries with a measured correlation bound

The [single-input concentration estimate](argument.md) can now pay the combined low-plane and image cost at the existing proof size. The rest of the budget depends on the realized prefix. This note gives a sufficient test valid for **any fixed legal L4 input** in the stated profile. It also spells out what is left to establish for arbitrary honest roots.

## Filtered challenge variance

Use the fixed [30-variable fp32 dense schedule](../witness/input/fp32_dense.aks). Pad the eight L4 rows to 256 positions in $R_{128}$ with zeros. Consider the integer linear map $V$ sending the eight challenges to the unwrapped response. Write $G=V^\top V$ with blocks $G_{ij}$ of size $128\times128$. A column within a block is a signed cyclic shift at all positions of one row. Thus the diagonal of $G_{ii}$ is constant at that row's energy. Write $E$ for the total input energy and
$$
 D=\sum_i\|\operatorname{offdiag}(G_{ii})\|_F^2,\qquad
 B=2\sum_{i<j}\|G_{ij}\|_F^2,\qquad
 F=\sqrt{D+B}.
$$
Use $Y=\|Vc\|^2$. The [earlier covariance argument](../proof.md) gives $\mathbb EY\le31.02821E$. This step is conditional on successful challenge construction, under the uniform filtered shell law with independent draws, sign symmetry, acceptance at least $\alpha=12/25$ and second-moment matrix bounded by $\lambda I$, $\lambda=31.02821/128$.

For a single diagonal block the diagonal contribution is deterministic since the challenge norm squared is 31. Under the unfiltered shell the square of the off-diagonal quadratic form has expectation $2\cdot31\cdot30\|\operatorname{offdiag}(G_{ii})\|_F^2/(128\cdot127)$. Condition on the support. Each sign appears an even number of times only for the same unordered pair. The support inclusion probability gives the displayed coefficient. Conditioning this nonnegative square on acceptance costs at most $1/\alpha$. Centering at its filtered mean can only reduce the expectation of the square.

Different diagonal blocks are independent. Distinct off-diagonal terms, and diagonal versus off-diagonal terms, have zero covariance since some independent challenge occurs linearly with zero mean. The term $2c_i^\top G_{ij}c_j$ contributes at most $4\lambda^2\|G_{ij}\|_F^2$ by applying the second-moment inequality twice. Therefore
$$
 \operatorname{Var}(Y)\le v=
 \frac{2\cdot31\cdot30}{128\cdot127\alpha}D+2\lambda^2 B
 \le \frac{3875}{16256} F^2.
$$

At positive gap $d=776026197-31.02821E$, use the smaller of the Markov bound and $v/(v+d^2)$ from Cantelli. Charge [encoding failure and sampler depletion](../extension/notes.md) at the actual energy allowance. The [calculation](admission.py) uses rational arithmetic and the earlier coefficient caps and candidate pool. No support-independence assumption on the filtered entries is used.

| $E$ at most | $F$ at most | Lower bound on one-nonce pass probability |
|---:|---:|---:|
| 24,200,000 | unrestricted | 0.029000 |
| 24,900,000 | 37,000,000 | 0.032024 |
| 24,920,000 | 30,000,000 | 0.032633 |
| 24,940,000 | 24,000,000 | 0.030877 |
| 24,950,000 | 20,500,000 | 0.031155 |

The last four entries use the larger variance coefficient on both terms. The exact $(D,B)$ expression can certify additional inputs. These sufficient tests can be combined pointwise because they all imply the same retry bound at a given input. They do not change any protocol threshold.

## Energy accounting

Use the [earlier off-diagonal Gram bound at L3](../joint/argument.md) to obtain a raw weighted response bound of 1,100,000,000 outside a joint exception below $2^{-200}$ including all 4,096 attempts. This requires the earlier L3 support test $D_0+25F_3+300L_3\le1,100,000,000$. It is separate from the L4 test above. A direct bound on $H$ can replace it. With $U\le11,000,000$, [AkitaJoint.highDigits](../joint/Joint.lean) then gives $H\le1,300,000$. The deterministic $C_{\rm bin}\le49,152$ follows from the layout.

For each predeclared choice in the following table, use the [tail proof](argument.md) and its stated hypotheses. The two numeric columns give the remaining allowance for $P$, or for $T+P$ in the first row. They assume the high-plane bound and full position coverage.

| Tail used | At $E\le24,200,000$ | At $E\le24,950,000$ and $F\le20,500,000$ |
|---|---:|---:|
| Low plane only, no T3 hypothesis | 11,850,848 | 12,600,848 |
| Combined with one T3 group | 800,848 | 1,550,848 |
| Combined with two T3 groups | 700,848 | 1,450,848 |
| Combined with three T3 groups | 600,848 | 1,350,848 |

For example, $22,150,000+1,300,000+1,450,848+49,152=24,950,000$. [Lean arithmetic](Single.lean). The **first row** applies to the earlier [placement family](../placement/argument.md) under the remaining tests. It does not require an independent T3 group. If testing the entire residual directly, use $T+H+P+C_{\rm bin}\le13,950,000$ with the last energy and correlation bounds. This avoids the L3 Gram test.

For partial coverage use $U^*$ in the low-plane or combined estimate and subtract the [uncovered excess](argument.md) from the residual allowance. In this case either test the high energy directly or recompute its upper bound with the larger $U\le11,000,000+\Delta$. The old high-digit implication cannot be invoked with a larger low energy for free.

## Probability statement

Fix one route and include membership in its test class in the event. No normalization is performed. For the L4 contribution the event is that a response was selected at L3, the path satisfies the stated class requirements and L4 exhausts 4,096 attempts. Charge $2^{-176}$ for the combined tail, $2^{-204}$ for the low plane with mixed positions, $2^{-200}$ for the L3 raw energy test, and $(971/1000)^{4096}$ for L4 failure at admitted energies. The $2^{-6906}$ rank allowance is available only for the earlier placement family or another independently established exception of that size. The optional $2^{-237}$ term covers L3 exhaustion on the [histogram class](../joint/admission.md). Unneeded terms may be omitted. The [exact sum](mixed.json) is less than $2^{-173}$.

The bound remains valid for arbitrary fixed honest roots **on paths satisfying these conditions**. To get the requested average for each root, add the probability of the still-uncovered paths, or give a different analysis on that complement. A conditional probability after dividing by the class mass is not asserted. Even a perfect L4 estimate would leave the other folds to be checked.

## Reality checks

The [exact Gram implementation](fixtures.py) uses integer negacyclic cross-correlations. In the [saved output](fixtures.json), two synthetic tensors with identical energy 24,919,398 give different answers. With dispersed signs the lower bound on a single pass is 0.142720. Aligned signs give only 0.000983 from this method, which is inconclusive. These are input shape tests. Honest reachability is not claimed for them.

The earlier [reachable exceptional prefix](../reachability/prefix.md) is different. The independent Rust calculation deliberately uses only the first 244 positions of each of seven rows. The new calculation reproduces its energy 30,141,300 and both Gram sums exactly. The full known segment without the compression suffix has energy 31,217,903. The previous lower bound on conditional exhaustion for that exceptional prefix remains in force. Thus a proof for arbitrary requests needs a probability over histories, even if it can handle nearly every individual input with simple tests.
