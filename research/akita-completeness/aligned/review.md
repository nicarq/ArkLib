# Reproduction and limitations

[Summary](argument.md) · [Proof](projection.md) · [Related Lean results](fragments/README.md)

## Evidence

* [Baseline](baseline.log) matches the previously failed [aligned input](../moving/controls/aligned.log). [Hashes](input.sha256) identify the root, points, challenge masks and setup. The development traces in [diagnostics](diagnostics/) include intermediate attempts. Only the [final rank trace](rank.log) enters the numerical result.
* The [frozen inputs](frozen.sha256) record the solver and four additional SHAKE seeds from 128 new operating-system random bytes. They were drawn after fixing the algorithm. The [runner](run.py) reuses the exact root. [Original and draws 1–2](first.jsonl), [draws 3–4](last.jsonl) and [traces](cases/) include every outcome. On draws 2 and 4 the first four kernel vectors of row 5 reached rank 510. The solver automatically found a fifth vector supplying the last coordinate. The test checks the accumulated rank in each row.
* [Independent polynomial verification](independent.py) checks 17 image targets for each of rows 1, 5 and 6 including the zero targets on inactive inputs. It verifies 511 independent ordinary-product coordinates by reverse elimination of the kernel shifts. The [low-row test](low.log) uses the nonzero B1 slice 2 and prioritizes columns that touch it. The [high-row test](high.log) uses the two B0 contributions. Before correction, the lifts disturb the earlier ordinary products for respectively 17, 4 and 17 targets. Three separate replays from the same setup change only one image by one each. The [prefix reconstruction](prefix.py) recomputes the partials and all early images, both compression chains and the fixed tables using integer arithmetic. It explicitly checks that B1 slice 1 vanishes in the aligned example. This independently checks three projections. The full low-group elimination still relies on the C++ implementation.
* [Six tests](tests.py) check the schedule and reference inputs, positions including malformed controls, all recorded group ranks, exact digit histograms using a separate generating-function recurrence, the common envelope and all five final probabilities using 85-digit decimal arithmetic. The rank and energy checks are conditional. None of the observed frequencies enters the probability estimate.
* [Lean](Aligned.lean) checks the correction and fiber count, two address facts, worst-case allowance and rounded arithmetic. The [additional seven declarations](fragments/README.md) isolate retries and conditional exponential moments. The [earlier local](local.log) and [independent](verify.log) runs checked the first eight declarations. The [final quick replay](quick.log) checks all fifteen. The full ArkLib axiom sweep concerns the library modules. These research files have their own independent axiom reports.

## Literature and consultation

The [IACR graph search](layout.json) returned [Akita](../refs/akita.pdf) first. The paper identifier and PDF digest in the [index record](paper.json) match the local manuscript. The graph pointed to direct packing, folding, the model assumption and the conditional completeness step. The exact requirement appears at [equation (340)](../refs/akita.txt#L10571). The [second search](tails.json) surfaced work on rejection sampling under different input laws. No such law is assumed for accepted Akita digits.

The [consultation question](question.txt) concerned an earlier plan with 72 uncovered positions. [Opus 5.5](consult.json) suggested aggregating marginal deviations without inter-position independence. It reported no shell access and did not run its own search or calculations. The final method instead establishes more available image directions and pays the maximum on 16 positions. No numerical claim from the consultation is used.

## Reproduction

From the research root with the same Mathlib build, Python 3.11 or newer, a C++17 compiler with 128-bit integer support and a little-endian host, run one of the following.

~~~sh
bash aligned/replay.sh --quick
bash aligned/replay.sh --local
bash aligned/replay.sh --verify
bash aligned/replay.sh --full
~~~

The quick mode checks the recorded results and all local Lean declarations. Local mode also regenerates the original rank and energy result. Verify mode independently checks the three image changes. Full mode combines these and recomputes all four additional cases. The first three modes ran separately during this investigation. The four additional cases ran once with the frozen solver. No network access is needed for these replays. External-source checks are documented separately in [the repository survey](fragments/README.md).
