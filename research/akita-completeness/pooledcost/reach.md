# Honest reach, raw tests and constant inputs

The [locked definitions](Statement.lean) and earlier physical comparisons are those of revision `6d3aa491f08cc752bbfda81a08031ac30a5880f4`. Source paths without links are relative to the research root. No proof fields, checks, retries, randomness or lengths change.

## Results

Use the ideal, one-group direct 30-variable experiment of historymass/README.md with $q=2^{32}-99$, fixed admitted root and ordinary opening query independent of the setup and coins. Reuse the paged setup at repeated addresses. Reserve independent outputs at distinct fresh labels. The original 73,231-byte plan uses six balanced radix-eight slots at L0, then three balanced radix-16 slots at L1 and L2. The raw law takes one unselected proposal at each level through L2, retains earlier stops and extends the L2 low and carried middle residues through L2 failures. The actual reached expectation instead uses the first-success rule of 4,096 attempts on each earlier level and keeps the original subprobability. The D considered here is the charge of pooledcost/law.md with one shared opening point in a raw proposal.

The numerical results use the earlier written projection, selection, physical-pricing and sampler arguments specified below. The calculations use second and fourth moments for the raw event and conditional sign counts for the actual charge.

* **[Sharper reach](guards.md).** The raw pre-L2 stop probability is below .000420623 on every admitted input. On the covered periodic family even the combined exclusions with pricing guards are below 6,573 ppb. They are below 2.592 ppb for every nonzero constant and .180 ppb for the all-ones table. For either numerical choice of the neighboring-digit polynomial this bounds the corresponding loss by .171 and .012 ppm on these last two classes.
* **[Actual D for constants](constant.md).** All $2^{30}$ original entries equal any $c\ne0$ and the ordinary query is arbitrary. Then $10^9\mathbb E[1_{R_2}D]\le46647$. The separate direct L3 exhaustion bound is 3,056,316 ppb including response. Previously the c equal to one bound was 82,909 ppb in fewlanes/README.md. For $c=0$ D is zero by zerorow/README.md. These are upper bounds on the original quantities.
* **[Additional fixed inputs](periods.md).** Under a digit-period test and one of four opening tests the three-template prices transfer to further repeated rows. For example, a least period of five and a unit in the lane span gives at most 97,324 ppb for the original response. The other image costs of residualrank/response.md remain separate.
* **[The uncapped weighted comparison](fourth.md).** Let E be the raw path reaching the L2 search with enabled allowance and positive multiplier. For all nonzero rows in the periodic family below, $\mathbb E_{\rm raw}1_E(T-1480)_+>17$, where T is exactly fourword/residual/README.md equation (2). The lower bound exceeds 130 for all nonzero constants. The proposed sufficient target 4.8 therefore fails.
* **The maximum comparison.** For the same periodic family and every fixed j, $\Pr_{\rm raw}[E,L_j+M_j>16971]>.944433193$. For every nonzero constant c the bound exceeds .948728258. Thus even a single column rules out the sufficient 8,078 ppb maximum-event estimate of fourword/residual/envelope.md.
* **[Physical evaluator](periodic/evaluator.py).** Exact centered allowance and multiplier, earlier reach flags, valid proposal cost, low and carried middle energies, uncapped T, and credit placement on supplied finite proposal laws. The included generator reconstructs the full constant-input history through S3. The tests use deterministic sample tapes and synthetic branch controls. No probability estimate is taken from these samples.

The periodic family for the two obstructions consists of all nonzero admissible digit rows repeated 1,024 times with a digit-column period among 1–10, 12, 14, 16, 18, 20, 24, 28, 32, 36 and 40. A partial final period is allowed. The signed case permits admitted copies $s_i V$, where $s_{i+16}=s_i$ and the digit period is among 1–10, 12, 14, 16, 18, 20 and 32. The arbitrary fixed query remains unrestricted in these claims. All nonzero constant original inputs belong to the unsigned period-five class. Zero does not satisfy either lower bound.

The maximum and weighted results are obstructions to particular sufficient inequalities. Neither supplies a lower bound on rejection, on D or on the smaller $T'$ of envelope.md equation (3). The [signed comparison](weighted/README.md) and [unreduced fourth-power variant](weighted/variable.md) require separate lower bounds. These comparisons leave the smaller autocorrelation choice and the unrestricted expected response at the diagnostic budget open.

## Reach before the L2 search

The field projections and coin assumptions are those of refs/akita.txt §10.2, Theorem 10.9, historymass/README.md § Experiment, carry/argument.md § First passing draws at L0, L1 and L2, and selectors/openings.md § Point law. At an admissible request, honest algebraic checks are exact. Before the L2 search account for the two earlier response stops, tensor reduction and proof-of-work exhaustion. This uses valid scheduled inputs and the preselected fresh ideal oracle law, without infrastructure or I/O failures. This calculation makes no assertion about an adversarially selected request, fixed deterministic hash seed or actual code performance.

At a fixed response scalar condition on all supports and earlier data. The sign moment generating function is at most $\exp(V t^2/2)$ where V sums squared absolute weights. Each sign of a given mask occurs at most once in that scalar. No independence between output scalars is needed. The colex streams are unfiltered and signs are independent of supports. Use the first excluded integers in both directions and union over the scalar tests.

| Proposal | Number of scalar tests | V | First excluded magnitudes | One-draw failure upper bound |
|---|---:|---:|---:|---:|
| L0 general | 5,242,880 | $1024\cdot71\cdot64^2$ | 149797 and 112348 | .0032792826 |
| L1 general | 524,288 | $110\cdot31\cdot16$ | 2185 and 1912 | $1.5\cdot10^{-9}$ |
| L0 constant | 64 | $1024\cdot71$ | 1756 both sides | $8\cdot10^{-8}$ |

The constant improvement follows from the exact common S in constant.md. Every L0 scalar is a digit of c times one of these 64 signed sums. A magnitude at most 1755 suffices simultaneously at every digit. For $c=1$ the deterministic bound $1024\cdot51=52224$ suffices, so no L0 loss. For earlier first-success histories each response exhaustion costs below $2^{-28672}$ since each unselected failure probability is below $2^{-7}$. For nonnegative tests of selected values and independent continuing draws use the upper transfer $251/250$ through L1. It does not apply to events on selected nonce indices or rejected tapes. All support, rank and image exceptions are integrated on their unconditional laws.

The schedule witness/input/fp32_dense.aks has subring packing at L0 and L1. The L2 evaluation-trace input has 22 coordinates, with tensor split two and tail 20. At any fixed incoming point the single factor is a nonzero polynomial of degree at most 22 in fresh coordinates by refs/akita.txt Theorems 5.1 and 10.9. The loss is at most $22/q^4$ without conditioning the fresh point on success. Each active proof-of-work site has slack seven, so exhaustion costs at most $e^{-128}$. A coarse upper limit of $2^{64}$ sites suffices by the checked schedule query count in independent/sources/akita-params/src/transcript_grinding.rs and the nonce policy in independent/sources/akita-transcript/src/grinding.rs. The ideal experiment takes field points directly. The script also leaves room for an optional codec bound of $2^{-161}$ per challenge message if at most $2^{64}$ such messages are used, as described in independent/sources/akita-transcript/src/proof_stream/channel.rs. These additional losses together are below $2^{-96}$. The tensor stop is counted conservatively as in the paper. In the inspected implementation opening_reduction.rs computes the factor and opening_layout.rs uses it in the linear combination. That step alone does not show an explicit rejection on zero.

For all requests this proves high reach **before** the extra pricing conditions. More generally any lower bound proved by this method must account for the probability of an additional stop if the experiment includes one. The paper's honest schedule and ideal oracle specify the stops used here.

## Exactly when the two pricing conditions hold

Write $S=512\cdot10^9$, $M=509958579976$, $\alpha=3/5$, $g=S-\alpha M$, $\gamma=200/199$, $\beta_0=37/25000$. Let $p_i$ be the original cell tariffs and $s_j$ the sum of image energies in column j. Use $m_i=4$ in band 1 and 5 elsewhere.
$$
 W_j=\min\left\{\sum_k p_i(e_k),m_i p_i(\lfloor s_j/m_i\rfloor)\right\},
 \qquad V=\sum_jW_j,\qquad a=\alpha V .
$$
The 300 T2 image polynomials each supply eight digit cells. For an image that is identically zero the centered contribution is zero. Otherwise use the specified whole, split or residual assignment. On one cell with logical half energies A and B these contributions are respectively
$$
 p_i(A+B)-\mu_i,\quad
 (p_i(2A)+p_i(2B))/2-\mu_i^{\rm half},\quad
 \pi_i(A+B)-\mu_i^{\rm residual}.
$$
Take the exact means rounded upward in collective/mixture.log and the quartic in collective/mixture.py. Let z be the sum of all centered contributions. By the whole prices, convex-before-rounding half inequality with one unit slack per half-designated cell, and the quartic majorant, $V\le M+z$. This uses collective/README.md and general/README.md with the original inventory. For a zero image the zero-energy price is below the center and the convention remains conservative.

Here $x_D=\alpha z/g$. The multiplier is zero at and above .99, $1/(1-x_D)$ at or below .8, and five in between. The enabled allowance is $a\le S-g/100$. Since $a\le S-g(1-x_D)$, both conditions together are **equivalent** to $x_D<.99$. This is a deterministic condition on any physical prefix under the supporting inequality and is checked by Pool.ReachTail.enabled_iff. The cheaper quantity $\alpha(V-M)/g$ only gives a lower bound on $x_D$.

On the periodic family use the retained comparisons in oneextension/README.md § Image comparisons and exceptions, splitprice/README.md and signed/credit.md. Their assumptions and the liveness checks are detailed in fourth.md. In particular the group comparison is applied to nonnegative integrands one projection at a time. On a whole comparison, bound every assigned centered price by $f_i(e)=\lceil\pi_i(e)\rceil+1-\mu_i$, replacing f by the average of the doubled-half terms on all potential half blocks. This covers all assignments by convexity. Ignore the zero-half omission only after paying for its probability. Using signed/quote.py and splitprice/split.py, the 24-norm of the positive part on the retained submeasure is at most .216700 on whole outputs and .227616 in the four-split bound. The one-split estimate is covered by the latter. Markov at .99 therefore costs below $5\cdot10^{-16}$. Keep the prior $5\cdot10^{-12}$ and $2^{-39}$ raw reserves for image, source and moment hypotheses. These reserves dominate the specific activation, determinant and rank errors used here. For the additional cyclic rank proof see [constant_checks.log](periodic/constant_checks.log) and periods.md. The signed-credit and source calculations use raw comparisons before early selection with the selection transfer included, hence they also upper-bound the analogous one-draw joint losses.

The following are the initial exponential estimates, superseded by [the exact signed-sum improvement](guards.md). They are conservative joint exclusion bounds for failing to reach with both pricing conditions **or** being removed by the retained source tests. They include these reserves and are computed with exact rational upper estimates in [probability.py](periodic/probability.py).

| Law and input | Excluded mass at most |
|---|---:|
| One draw, periodic family | .00327928401 |
| One draw, nonzero constant | $8.047\cdot10^{-8}$ |
| One draw, all ones | $1.486\cdot10^{-9}$ |
| Selected earlier values, periodic family | $6.820\cdot10^{-12}$ |

For a bounded nonnegative raw statistic $0\le F\le B$, dropping these conditions changes its mean by at most B times the relevant excluded mass. For an event take B equal to one. One may always discard indicators for a nonnegative upper comparison with the extended law. A small mass alone does not justify removing a guard from a lower bound on a large statistic. The [weighted calculation](fourth.md) keeps the good submeasure inside every term instead. These arguments do not license replacing a preselection expectation by a postselection one.

## The maximum test

At a fixed column j let $Y=L_j+M_j$ as in fourword/residual/README.md. These are two low and two carried middle energies with the actual shared L2 masks. For a raw response z, each scalar contributes the corresponding weighted square of $d(z)=((z+8)\bmod16)-8$ or $d((z-d(z))/16)$. Define $X=Y-19264$ including failures of the L2 proposal. The complete low and middle reference has four centered cells, each with second moment 157352. The use of genuine low residues in fiveactive/moments.md requires no parity correction.

Let u be the retained-prefix indicator including E, the source and comparison tests above, and no condition depending on the prospective L2 masks. Write $m=\mathbb E u$. Use fiveactive/moments.md §§ The two centered pairs, Replacing low powers inside moments, and pairedlanes/pricing.md § Which orders can start at one. For the lower second moment isolate the two constant pair contributions of 314704 each. Every other term has absolute mean bounded by the corresponding nonconstant term of the absolute envelope $F_2$ at probability one, including the common-phase low replacement error. To see the direction, the uniform pair moment is multiplied by m. Each nonconstant or replacement term is integrated on the submeasure after taking its absolute envelope and extending by zero. Its norm on this unit-mass padding is bounded by the same nonnegative comparison as at full mass. Thus
$$
 \mathbb E[uX^2]\ge629408m-(F_2(1)-629408).
$$
No one-sided negative-term deletion is made for this lower estimate. The upper fourth moment may use the signed bound $S_4(1)$ because all L2 masks are averaged. The source uses seven separate pairs plus ten late products, with the three-template improvement where proved in constant.md or periods.md. The exact recomputation in [probability.log](periodic/probability.log) gives $F_2(1)-629408<127181$ and $S_4(1)<1582698534560$ on the pairs case. This is an unnormalized bound, so m is never used as a denominator.

For $0\le c<2293^2$, the event $Y\le16971$ implies $(X^2-c)^2\ge(2293^2-c)^2$. Expanding and integrating gives
$$
 \Pr[u=1,Y>16971]\ge m-
 \frac{S_4(1)-2c(629408m-(F_2(1)-629408))+c^2m}{(2293^2-c)^2}.
$$
For a mass floor $m_0$ put $d=2293^2$, $u=629408m_0-(F_2(1)-629408)$ and use
$$
 c=\frac{du-S_4(1)}{m_0d-u}.
$$
In both rows $0<c<\min(d,2\cdot629408)$. Hence the bound increases with $m$, so the mass floor suffices. With [the signed-sum exclusions](guards.md), [probability.py](periodic/probability.py) gives the following strict bounds on each fixed column.

| Input | Absolute and signed comparisons | $10^9(1-m_0)$ | Lower bound on $10^9\Pr[E,Y>16971]$ |
|---|---|---:|---:|
| Listed periods | Separate pairs | 6573 | 944433193 |
| Nonzero constants | [Three templates](constant.md) | 2.592 | 948728258 |

A single column suffices to rule out the 8,078 ppb maximum-event estimate in [the neighboring-digit calculation](../fourword/residual/envelope.md). This event includes L2 failures. There is no new prover test.

## Reference evaluation and the conditioning boundary

The [generator](periodic/generate.py) combines the locked moving/history.hpp and reference/profiles.cpp with their original field and packing headers. The constant root uses one copy of the 2048-entry polynomial, all 512 repetitions per digit, and all 1,024 blocks. It verifies the E0 partial identity, the actual ordinary product identities and selected direct reductions against grouped products. The common setup tape supplies T0, T1, T2 and the binary chains. The resulting S2 and S3 contain the physical values at all 30 by 1024 and 12 by 512 cells. L0 and L1 interval failure stops before later decompositions. L2 failure extends residues by a multiple of 4096 for the low and middle tests only. The actual proposal bill is zero on failure. The tensor factor follows independent/sources/akita-types/src/extension_opening_reduction.rs with selectors/openings.md's point order. An external flag supplies any omitted schedule or proof-of-work failure. The simulation assumes these independent steps succeed, with explicit controls for stopped histories. It does not execute a transcript hash or estimate its behavior.

[simulate.py](periodic/simulate.py) uses the original colex ranks and assigns sign bits in the two magnitude groups in refs/stream.rs, lines 799–877. The older denseb/masks.py instead fills all occupied indices in global sorted order. Both are conditionally independent signs. The simulation checks identical L0 support and agreement with the older L1 and L2 streams. The setup and point fixtures use the earlier deterministic SHAKE test streams. Identical output in the two fixed-query controls follows from constant E0 partials. The status fields in the files are pass0, pass1, tensor nonzero and pass2 in this order. Later fields after an earlier stop need not have been sampled.

The generic evaluator accepts physical arrays plus a supplied, prior whole/half/residual designation of the prescribed counts within each block. It does not infer a general assignment from the output energies. For this constant generator I use the first available rows, as in pooledcost/replay.py. In the eight initial designation blocks, the full T0 observation span stays invariant under shift by 64 and has no nonzero part supported on addresses below 640, by a tail unit. Thus foldlaw/argument.md prunes no rows and the first remaining row minimizes the intersection in halfrows/halves.md. For blocks 23–28, the T0 observation dimension r is at most two units of 1,024. With x nonzero there is a nonzero full interior S1 row in each window. Its T1 product is uniform by free low entries, giving slice rank $d\ge2$. Then $r+t\le d+4<8d-1$ by halfrows/pairs.md, so rule one needs no pruning. At x zero either the same argument applies to a live interior E0 row or the block source vanishes and the assignment is immaterial. The all-zero c case is deterministic. The earlier prescription says to keep four remaining rows and does not specify a unique choice at every tie. The replay resolves ties by ascending index. All quantitative estimates above cover every prescribed assignment.

The evaluator sums the original ceilings at 50-energy intervals, cap S, then applies $P=1_{\rm valid,enabled}(\min(S,\sum C_j)-a)_+$. The exact finite-law calculation is
$$
 D=\frac{\gamma}{g}m(x_D)(\mathbb E P-\beta_0 V)_+ .
$$
The function `conditional` applies the positive part after the supplied weights sum to one. A few simulated values do not yield the full conditional expectation. The sample bills, maxima and T are in [evaluator.log](periodic/evaluator.log). Each computed x, V, multiplier, price and single-draw comparison is independently cross-checked against pooledcost/replay.py, with additional synthetic tests of nonzero credit and branch endpoints.

There are two boundaries worth separating. The paper's nonce history already contains the tensor endpoint and nonzero factor. The evaluator's reached flag uses that stop. In pooledcost/law.md the proposed bill averages over a single common point and a single common mask set, with stops at zero. The fixed_point=False finite calculation uses this latter convention. A point held fixed while averaging masks only is a different statistic. The fixed_point=True control requires the same packed opening as well as the same S2 input and T2 images, and a reached history. Callers must supply a common underlying history with those tapes, as array identity alone cannot prove provenance. The cited comparisons and estimates for D use the first, explicit pooledcost convention. They do not move a credit through conditioning on the opening point. The two raw test lower bounds keep the tensor stop conservatively under either convention.

## What the fixed histories show

[Three replays](periodic/scores.log) compare the original fourth-power statistic and two choices of the fourth-power alternative. The entries are ceilings of weighted upper bounds in parts per million. The computation keeps the original block assignments, energy caps and actual weights. It drops the cap on the stochastic sum only for this upper comparison. [scores.py](periodic/scores.py) checks the first column against the independently computed $T$ to within one millionth of one part per million.

| Sample | $T$ | Fourth-power $k'=k$ | Fourth-power with smaller autocorrelation fee | Actual proposal $P$ |
|---|---:|---:|---:|---:|
| one | 3702 | 2512 | 73 | 0 |
| other | 3540 | 2450 | 11 | 0 |
| full | 3920 | 2688 | 22 | 0 |

The first two share their earlier prefix. These are deterministic fixtures. They say nothing about the frequency of a large score or the conditional mean of $P$.

## Verification

Run `bash check.sh --kernel` in `pooledcost`. [The replay driver](../leanpool/experiment.py) rebuilds the tariff, compiles the generated C++ code, and compares all numerical output to the archived logs. [The controls](periodic/controls.py) check the small sign counts and reconstruct 12 channels of each of four histories by a separate negacyclic product. The [constant-input calculation](periodic/constant_checks.py) passes the unrounded coefficients to [the final prices](periodic/constant_price.py) through a temporary file.

[ReachTail](pool/modules/ReachTail.lean) proves the multiplier test and the single-column moment inequality given the moment bounds. [WeightedTail](pool/modules/WeightedTail.lean) checks the weighted tangent and integration. [SignedHinge](pool/modules/SignedHinge.lean) proves the sign comparison. The physical source comparisons, sampler law and their application to honest histories remain written arguments.
