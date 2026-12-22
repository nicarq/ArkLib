# A smaller exhaustion probability on five energy tests

For **every fixed admitted input and ordinary query**, the joint probability of reaching L3, satisfying at least one [original test](../balanced/README.md#what-to-measure) and exhausting the 4,096 attempts is at most **0.000060952**. The previous upper bound for this same event was 0.002026239. Each test can instead be enlarged by 1,187 units and the resulting joint probability is at most **0.002010466**. **The unrestricted probability remains open.** The tests are evaluated on the selected masks for the joint event and on one raw draw for the sufficient conditions below.

Keep the [earlier honest law](../../historymass/README.md#experiment), with the original shared tape, all earlier stops and the same direct proof of 73,231 bytes. The estimates impose no condition on ranks, periods, activity or support. For the actual low and carried middle pairs and sum of image energies let
$$
 d_j=L_j+M_j+s_j-19264-4816m_j,\qquad
 T_s=\left(512^{-1}\sum_j(d_j-s)_+^4\right)^{1/4}.
$$
Use [the physical definitions](../balanced/opening.md#physical-columns). For one row of the following table let C be the union of its five tests, with $T_s$ at most the corresponding entry. Each line applies on its own.

| $s=0$ | $s=1000$ | $s=2000$ | $s=3000$ | $s=4000$ | Upper bound on $\Pr[H_3\cap C]$ | Sufficient residual mean |
|---:|---:|---:|---:|---:|---:|---:|
| 4272 | 3314 | 2350 | 1380 | 406 | 0.000060952 | 0.003917704 |
| 4741 | 3783 | 2819 | 1849 | 875 | 0.000200962 | 0.003778452 |
| 5050 | 4092 | 3128 | 2158 | 1184 | 0.000501292 | 0.003479749 |
| 5262 | 4304 | 3340 | 2370 | 1396 | 0.001002083 | 0.002981672 |
| 5459 | 4501 | 3537 | 2567 | 1593 | 0.002010466 | 0.001978753 |
| 5569 | 4611 | 3647 | 2677 | 1703 | 0.003012746 | 0.000981905 |
| 5639 | 4681 | 3717 | 2747 | 1773 | 0.003908466 | 0.000091038 |

For any line, the last entry is a **target** for the raw mean of [the residual](retry.md#what-remains-outside-the-tests). A sufficient stronger condition is that the raw probability of reaching L2 and failing all five tests be at most this entry. The raw measurement uses one proposal each at L0 and L1 with their stops, then one fresh tuple of the 30 L2 masks shared across all columns, extending low and middle residues through failure. It needs no point, high digit, extra image law or conditioning on reaching L2.

## Where the improvement comes from

For an independent uniform column j and one raw draw through L2, put $H_j$ equal to the actual high pair energy, zero on an invalid decomposition or earlier stop. The [high calculation](proof.md) controls both channels using their **common** mask signs and support. It gives, in particular,
$$
 \|(H_j-900)_+\|_4\le332.684,\qquad
 \|(H_j-966)_+\|_4\le315.276 .
$$
These are bounds over the joint draw of the column and history. They make no per-column or conditional-history claim. For the original reached mass through L1 followed by one raw L2 draw the ceilings are 332.958 and 315.536. With first-passing selection also at L2 they are 333.431 and 315.983. [audit.py](audit.py) checks these conversions using the earlier [selection factors](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) 1.003291 and 1.009 on fourth moments.

[The retry argument](retry.md) uses all 83 centers in [the table](curve.csv) as candidates for a nonnegative combination. The variable point payment works at 1,536 different ranges of the conditional retry power mean. [The certificates](picks.txt) give one combination per line of [the full results](gates.log). They require no fit to observed requests. No cap, acceptance test or proof field changes.

## Verification

Run `bash pooledcost/check.sh --kernel` from the research directory. [The driver](../../leanpool/experiment.py) builds the opening schedule and the [scalar and position checks](certify.log), [phase costs](phases.log), [ordered lists](profiles.log), [covariance and moment integrals](charge.log), [independent checks](audit.log), [retry prices](retune.log) and [resulting tests](gates.log) on fresh data.

[HighPairFourth](../pool/modules/HighPairFourth.lean) and [HighPairAssembly](../pool/modules/HighPairAssembly.lean) check the fourth-power steps, conditional on their input bounds. [GridRetry](../pool/modules/GridRetry.lean) and [RetryGate](../pool/modules/RetryGate.lean) handle the block hinge and survival implication. [RetryMixture](../pool/modules/RetryMixture.lean) proves the comparison, averaging of a nonnegative combination and the implications for the first and fifth rows under the stated rational bounds. The physical observations, analytic moment estimates and numerical certificates remain separate written and computational steps. [The literature record](sources.md) lists the scope of the comparisons.
