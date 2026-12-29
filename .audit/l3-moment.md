# Unrestricted L3, work from bf4247712

Branch `akita-offset-completeness`, local only. See
[the decision trail](l3-backward.tsv) from row 117, starting
2026-12-29 20:43 UTC. The exit condition was a checked proof
of (18) or a reproducible mathematical obstruction identifying
the missing prior estimate. The **obstruction** is established.
The unconditional theorem is open.

## What to use next

Read [where the source assumption fails](../research/akita-completeness/original/diagnostics/mask_sources.md)
and [the restricted moments in (45)](../research/akita-completeness/original/diagnostics/mask_bands.md).
A whole family of requests has too few possibly active cells
on every tape. Even allowing arbitrary earlier partitions,
the joint density in (38) covers less than 2⁻³⁰⁷¹ per pair
on that family. L₂ passage exceeds 799/800. This rules out
paying for the absence of the density as a rare rank exception.
No lower bound on the actual uncovered cost follows.

Use exact total middle and high energy, the true edge mass and
a restricted low moment on each part. The minimum applies
before summation. Select different rates when justified.
This reduces (18) to the graph certificate, (45) and the q₀
remainder (33) without any rank requirement. On parts with a
good source projection one can use (46). On other parts,
including possibly rank zero, one must prove a joint estimate
under the real prior or account for the actual residual bill.
The blind replacement by independent marginals underestimated
the tail in 238 of 625 reduced cases. The remaining problem
concerns joint upper energy and low energy on enabled histories,
and coverage on the others. No field of Retained.Estimates
has been discharged.

## Eight verified units

| Commit | Rows | What changed |
|---|---:|---|
| 58bcd11a7 | 117–120 | [One factor](../research/akita-completeness/original/diagnostics/mask_moment.md) with a marginal raw source. A deliberately lowered 1.542 ceiling failed against 1.543. |
| 2ceddf3d5 | 121–122 | [Four low cells](../research/akita-completeness/original/diagnostics/mask_blocks.md) from two marginal exposures. The all-tape example has later rank zero and an earlier low comparison outside mass below 2⁻⁵⁰². |
| 9ca5bb98b | 123–124 | [Conditional transfer](../research/akita-completeness/original/diagnostics/EntropyScope.lean.in) of (32) and (33) to the unchanged profile price. |
| bd1faf0f7 | 125–126 | [Conditional saturation](../research/akita-completeness/original/diagnostics/mask_bias.md) above 2⁻¹¹ before coverage, plus a separate prior exclusion for the observed scalar bias when a raw donor is available. |
| dc3bef1db | 127–129 | [Weighted comparison](../research/akita-completeness/original/diagnostics/mask_weight.md) using the same masks at all digits. The squared-mean shortcut fails. |
| 68a8dfa2a | 130–131 | [One capped upper mean](../research/akita-completeness/original/diagnostics/mask_weight.md#a-single-capped-upper-mean-suffices) replaces the second moment on qualifying parts. |
| 515605daf | 132–133 | [Forced zeros and conditional correlation](../research/akita-completeness/original/diagnostics/mask_sources.md). The latter gives a conditional cost above 2⁹⁴ and a prior exclusion for approximate rotational copies with an eligible source. |
| be0ea6b67 | 134–136 | [Rank-independent transfer and exact rate comparisons](../research/akita-completeness/original/diagnostics/mask_bands.md). No hypothesis that a minimum number of cells have positive rank. |

The dense and rank-zero prefix energy maxima in row 118 were
exploratory outputs, 53752 and 22058, from the two earlier
fixture replays. They only motivated checking actual conditional
mask mass. The rigorous claims above use the later replay
certificates. The reference RMS and parity tests are exact
comparisons of proof techniques, with no inference about the
frequency of an earlier witness.

## Discarded high-energy pilot

I also tried a separate quadratic majorant for high digits.
This was a floating-point diagnostic only. The input was the two
physical X₂ prefixes used in rows 118 and 122. For each i take
j = 31i+7 modulo 512. Take the four 30-by-128 arrays giving the
high inputs at 171(i−2) and 171(j−2) modulo 512 and their translates
by 512. Modulate by exp(πit/128), Fourier transform in t and use
twice the largest eigenvalue of the four-row Gram matrix over
the first 64 frequencies as operator ceiling O. Use 31 times
the sum across rows of the largest of four weighted cyclic
squared norms as trace ceiling T, counting all four arrays.
The scratch calculation used

    b = (15/16) ln(81/80),   a = 3/126976,   w = abq,
    C(q) = 896bq(1−120²a) + wT + w²TO/(1−2wO).

For q in 1/20 through 16 in steps of 1/20 and positive
denominator, minimize (155 ln 2 + C(q))/(bq). The rank-zero
fixture median was about 6920 compared to the 1200 normalization.
On the dense fixture 384 of 512 pairs failed the denominator
test at q = 1. This was an unattractive bound and would still
have left dependence on the middle score. No part of the
certificate uses that pilot. The throwaway scripts and outputs
were under `/tmp/akita-moment.Nfr3p7oY`. No rerun requires them.

## Direct check of the two pilots

Run identifier `l3-moment`, 2026-12-29 20:43:12 UTC, fork
base `bf4247712`, last implementation commit `be0ea6b67`.
This supersedes the evidence pointers of rows 117–118 and
the threshold proxy used for the count in row 137. The first
count used prices at least 1000, which included a sentinel.
The following check counts the sign of the actual floating
denominator at q = 1 directly. It computes the response maximum
from the six packed rows of each regenerated third witness,
using 64-bit integers for squares and sums. The generators
verify the existing witness hashes. It reads no transcript.

Run from the research directory with NumPy and the replay
compiler available. The two data lines printed among the trace
lines are rounded here.

```text
22058 0 0.422559
53752 384 0.064199
```

```sh
PYTHONPATH=diagnostics python3 -B - <<'PYTHON'
from math import log
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import numpy as np
import residual_tape


def check(work, peak, failures):
    y = np.fromfile(work / "third.i8", np.int8)[: 3072 * 128]
    y = y.reshape(6, 512, 128).astype(np.int64)
    assert (y * y).sum((0, 2)).max() == peak
    z = np.fromfile(work / "prefix.i8", np.int8).reshape(30, 1024, 128)
    denom = []
    for i in range(512):
        ts = [
            171 * (j - 2) % 512 + o for j in (i, (31 * i + 7) % 512) for o in (0, 512)
        ]
        a = z[:, ts, :].transpose(1, 0, 2).astype(float)
        f = np.fft.fft(a * np.exp(1j * np.pi * np.arange(128) / 128), axis=2)
        f = f[:, :, :64].transpose(2, 0, 1)
        op = 2 * np.linalg.eigvalsh(f @ f.conj().transpose(0, 2, 1)).real.max()
        denom.append(1 - 2 * op * (3 / 126976) * (15 / 16) * log(81 / 80))
    assert sum(int(x <= 0) for x in denom) == failures
    print(peak, failures, min(map(abs, denom)))


with TemporaryDirectory() as folder:
    residual_tape._trace(Path(folder))
    check(Path(folder), 22058, 0)
with TemporaryDirectory() as folder:
    dense.run(Path(folder), 0, 0)
    check(Path(folder), 53752, 384)
PYTHON
```

## Reproduce the checks

From `research/akita-completeness/original`, with a fresh output
directory, run

```sh
python3 -B replay.py /tmp/akita-moment-replay --jobs 3 \
  --section mask_moment --section residual_price --section mask_relations \
  --section joint_entropy --section physical_traces --section uniform_images \
  --section signed_shifts --section shared_images --section entropy_rank \
  --section entropy_measure
ruff check replay.py diagnostics/mask_{moment,blocks,bias,weight,sources,bands}.py
ruff format --check replay.py diagnostics/mask_{moment,blocks,bias,weight,sources,bands}.py
```

The final run passed 21 scripts in ten sections. The six new
scripts are in `mask_moment`. The conditional dense and modified
odd fixtures are different. Only the first uses the joint
uniformity of 300 later images. The one-slot counts use no
sampling and include every root block and slot. The 48-term
Taylor lower bound for L₂ passage rounds down to 0.998790.
The numerical checks and applications to the field and physical
layouts are outside Lean.

The fork library separately passed `./scripts/validate.sh --axioms`
on 28354 declarations across 1506 modules. For the standalone
research check I ran the [incremental driver](l3-entropy.md#lean-verification)
using the pinned cache. No prepared module source had changed.
The driver rebuilt OverflowLaw and EntropyLaw, ran the comparator,
compiled the combined private scope with warnings as errors and
swept the research roots. The full cold command for reproduction
from the same research directory is
`python3 -I -B check.py /tmp/akita-moment-audit/checked --all --jobs 6`.
I did not rerun that cold build. The final incremental output included

```text
changed local inputs []
Built 2 modules
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
125 modules 2854 declarations
```

The private scope is additional to the sweep. I checked 40
axiom reports, 39 private results and
`AkitaOriginal.Stock.Overflow.challenge_of_response`. Each used
only a subset of propext, Classical.choice and Quot.sound.
The key conditional result is `equation_eighteen_of_bands`.
During development I corrected a failed exponent trial, two
deprecated rewrites, a missing inequality branch, an elaboration
depth issue and a proposition-instance mismatch. No new
elaboration limits or proof placeholders remain.

Only private research helpers, diagnostics, the replay registry
and audit material changed. The original statement, 73,231-byte
format, prover, verifier, setup, parameters, filters, caps,
first-passing nonce distribution and downstream accounting are
unchanged. All eight commits have contributor sign-offs. They
are local commits without cryptographic signatures. No push
or pull request was made. The scoped no-comments reviewer
reported no findings, holds or deletions.
