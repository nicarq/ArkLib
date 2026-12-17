# Scope and verification

[Main result](argument.md) · [Rank](rank.md) · [Joint law](energy.md) · [L4 calculation](next.md)

## Sources and independent input

The IACR skill with Graphify produced the [fold literature search](graph.json) and [rank search](other.json). The local Akita PDF matches the first snapshot by SHA-256. See [Akita 2026/1983](https://eprint.iacr.org/2026/1983), [indexed page 72](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=72), [the shared selector on page 42](../refs/akita.pdf#page=42), and [the planner discussion](../refs/akita.pdf#page=172). The numerical bounds in this directory are new conditional calculations. They are not claims of the paper.

Claude Opus 5.5 at xhigh was explicitly invited to use IACR with Graphify. It [declined the first mathematical question](opus.json). For a [separate statistical design question](statistics.txt) it [recommended](stats.json) a fixed number of independent seeds, one event indicator per seed, predeclared events and simultaneous intervals. It reported skipping its own literature search. It did not verify the mathematics. The [binomial interval calculation](intervals.py) uses [NIST's two-sided exact construction](https://www.itl.nist.gov/div898/handbook/prc/section2/prc241.htm) with a Bonferroni allocation across ten probabilities.

## Sampling and coverage

The [plan](design.md) precedes collection of the [saved random seeds](seeds.bin). The [trial program](trials.cpp) samples in the high image space warranted by the rank test, holding the lower setup fixed. The [generator](sample.py) separates SHAKE domains and uses fresh 256-bit seeds per history. A field sample rejects 32-bit words at or above the prime. A trial aborts replay if 32 spare words are insufficient. No trial did. A proposal uses 31 low sign bits and 98 position bits per challenge, discarding the other seven bits of the 17-byte block. This has the same distribution as consecutive ideal 129-bit challenges in the [specified colex stream](../refs/stream.rs). This is a distributional emulator, not a byte-for-byte transcript implementation.

| Event out of 1,024 | Repeated count | Simultaneous interval | Distinct count | Simultaneous interval |
|---|---:|---:|---:|---:|
| First proposal rejected | 2 | 0.0070–0.9849% | 3 | 0.0257–1.1559% |
| First $W>940000000$ | 228 | 18.7275–26.1112% | 299 | 25.2850–33.3436% |
| Selected and $W>940000000$ | 228 | 18.7275–26.1112% | 298 | 25.1918–33.2426% |
| Selected and $W>1122345803$ | 0 | 0–0.5834% | 0 | 0–0.5834% |
| L3 exhausted | 0 | 0–0.5834% | 0 | 0–0.5834% |

These [intervals](intervals.json) assume independent ideal sampling, with at least 95% simultaneous coverage. There is no inference of a significant difference between cases and no estimate for unconditioned setup. The analytical estimates are independent of the samples.

## Reproduction

From the private research directory run the first command for the new material, or the second to include the previous work.

~~~sh
bash law/replay.sh --local
bash law/replay.sh
~~~

The [previous sweep](prior.log) passed. The [new replay](local.log) recompiled the C++ programs, compared the arithmetic and rank results, ran ten tests, solved two explicit tape lifts, rederived both sample prefixes in Python and replayed all 2,048 histories. A final check doubled the Bernstein radius for weight-two image coordinates to 2,052. The rounded contribution increased to four parts per million. The checked [budget](next.json) includes that correction.

* The [rank test](rank.hpp) uses exact CRT elimination, checks every pivot and all isolated-plane counts, and checks both the repeated and distinct cases. It is a deterministic certificate of the premises of the counting argument. The [trial program](trials.cpp) separately recomputes the realized rank increment and compression directions for the first eight trials of each case. The remaining trials use the general estimate.
* [lift.cpp](lift.cpp) solves the high A2 equations, then changes the low tape to force a specified different B2 pair. It recomputes all 300 images, S2 and D2. [verify.py](verify.py) uses integer polynomial multiplication rather than CRT arithmetic, independently recomputes the formal high halves, replays the selected S3 inputs at the original B2 value and checks the new B2 value from the changed setup. It checks 768 affine table classes per family. It shares layout assumptions with the first implementation. No concrete setup seed or prover execution is claimed.
* [Transfer.lean](Transfer.lean) and [the axiom report](lean.log) cover ten lemmas under standard Lean axioms. They include the one-variable zero count, a counting step, numerical rank budget, packing identity, first-hit recurrence, one-sided square comparison, pair inequality, high-plane cap and two aggregate inequalities. The rank minor argument, probability measures, numerical matrix programs, endpoint calculation and full joint theorem remain outside Lean. The work has not received independent human verification.
* The scripts require Python 3.11 or later, a C++17 compiler with 128-bit integers, a little-endian host and the same local Lean and Mathlib installation as [the prior replay](../lean-check.sh). All new files are in the ignored private research tree. No external issue, pull request or public repository changes are involved.
