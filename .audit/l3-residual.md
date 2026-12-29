# L3 profile cost on arbitrary image ranks

This run on `akita-offset-completeness` began at a8ec15965 on
2026-12-29 at 18:24:51 UTC. See [the log](l3-backward.tsv) from
row 106 and [the deductions and numerical certificates](../research/akita-completeness/original/diagnostics/residual.md).
The prior rows run from 06:44:20 through 18:24:23 UTC on the same
date. The goal was [equation (18)](../research/akita-completeness/original/diagnostics/relations.md#what-still-has-to-be-proved).
It remains open. No hypothesis of Retained.Estimates was discharged.

## Decisions and evidence

Each implementation commit below has a contributor sign-off
from `git commit -s`. None has a cryptographic signature.

* Rows 106–108, commit 8ee898013. Comparing omitted
  readings to their individual maxima loses too much on some
  profiles. Initial simulations of repeated and dispersed cells
  served to select what to compare. The exact checker gives 18
  integer certificates for the replacement, including both mesh
  points around each quoted cutoff. The vector convexity argument
  does not require joint independence of different sets. Equation
  (21) is sufficient for (18) after charging a single exception.
* Rows 109–111, commit 18b6e7039. A pilot using only the
  first 640 slots cleared the k = 0 price. In the 1024-row replay
  the same exposure fixes every later image. A bound on the
  actual sum of absolute coefficients makes the sparse product
  fit the existing diagnostic accumulator. The full-law lower
  bound (22) is conditional on this one earlier observation,
  before applying coverage, and uses the specified k = 0 price.
  That observation has mass at most q^(−640·2048). In particular
  it gives no positive lower bound for the uncovered price. The
  first incremental bridge reported 27 dependencies.
* Rows 112–114, commit be44cf1b1. A floating-point pilot
  priced powers of the response excess above several thresholds.
  With the threshold 20000 the observed mean squared excess in
  units of 10⁶ was about 0.113 versus a suggested cutoff of 17.7.
  This pilot supplied no proof or prior bound. The retained test
  uses the two largest responses subject to allowed neighbors.
  Its envelope and grid probabilities use integers. The 226-bit
  support loss rules out a cheap uniform density bound on the
  full digit vector after fixing X₂. An average of 960-digit tests
  keeps the complete high energy. The remaining stock obligations
  for this route are (27) and E q₀ < B−2⁻¹³⁸. The latter includes
  profiles left outside the test as well as qualifying histories
  not recognized by the original coverage predicate.

The sign and support law, affine exposures, correspondence to the
folds, grid comparisons and numerical applications remain written
proofs or computations. The private Lean declarations check
conditional inequalities. They give no unrestricted estimate on
the shared tape. Earlier and later nonce selection, all caps and
parameters, the challenge filter, prover, verifier and 73,231-byte
proof remain unchanged. There was no push or public API change.

## Verification

From `research/akita-completeness/original` with the pinned
dependencies, the replay and cold verification commands use new
output directories.

```sh
python3 -B replay.py /tmp/akita-residual-replay --jobs 3 \
  --section residual_price --section mask_relations \
  --section joint_entropy --section physical_traces \
  --section uniform_images --section signed_shifts \
  --section shared_images --section entropy_rank --section entropy_measure
python3 -I -B check.py /tmp/akita-residual-cold/checked --all --jobs 6
```

Both nine-section replays passed, including a rerun after adding
the pair price. The cold command is for reproduction. The actual
standalone check used the [incremental driver](l3-entropy.md#lean-verification)
with matching pinned local sources. It rebuilt OverflowLaw and
EntropyLaw, compared the frozen target, compiled the private
scope with warnings as errors and swept 125 modules. The private
scope is separate from that sweep. The 29 reports cover 28
private declarations and `Stock.Overflow.challenge_of_response`.
All use a subset of propext, Classical.choice and Quot.sound. A generic finite sum
lemma and an explicit budget predicate kept the pair proof within
the existing elaborator limits. The separate ArkLib validation
`./scripts/validate.sh --axioms` passed from the fork root.
Ruff check and format check passed for residual_price.py,
residual_tape.py and replay.py. The scoped no-comments review
found no added comments or suppressions. Temporary pilots and
run logs in `/tmp/akita-residual.WsDp8AZ5` are disposable.

Selected output follows.

```text
axiomsweep: 28354 declarations across 1506 modules under #[ArkLib]
All requested validation checks passed.
changed local inputs []
Built 2 modules
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
125 modules 2854 declarations
reduced ranks [(0, 1), (1, 144), (2, 480)] product comparison fails 48
omitted 128 sets 4 cap only 19200 level 26900 price 495785701600 next 499723748448
omitted 384 sets 1 cap only -1 level 22100 price 497212935408 next 499938582480
L0 range -2 2
L1 range -350 413
L2 range -742 779
recorded A 566365259946 direct with bit caps 74067819281
support constant -1113204798228 slope sum 85435000 minorant mean above 513477601772 price before coverage above 1/256
flat A at 19000 513595750399 envelopes 496533385902 510928458215 flat prices 500634627177 513695884252
unprojected grid loss at least 226 bits, tilt bits [[190, 180, 164], [178, 168, 154], [167, 157, 144], [143, 135, 123]]
variance cap 84126 mixed rows 27 mean lower 19063 pass loss below 1/10000
checked residual_price
checked mask_relations
checked physical_traces
checked uniform_images
checked joint_entropy
checked entropy_rank
checked shared_images
checked entropy_measure
checked signed_shifts
Passed arithmetic and fixture checks. The response bound remains open.
```
