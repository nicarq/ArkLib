# Unrestricted L3, equation (45), from 23a0311f1

The goal was to prove (45) for every original request or isolate
a mathematical obstruction without changing the downstream
budget. Work stayed on `akita-offset-completeness`, local only.
[Decision rows 140 onward](l3-backward.tsv) start at 06:53 UTC
on 2026-12-30. The original completeness target is open.

Run `l3-band-20261230T065139Z` began at the (45) request.
Rows 2 through 139 precede this work, from 2026-12-29T06:44:20Z
through 2026-12-29T21:34:17Z. The immediately preceding
(18) run began at row 117, 2026-12-29T20:43:56Z. The
independent review of rows 140 through 153 found the start
row lacked these details. The appended correction preserves
the earlier trail.

## Decision

Stop attempting (45) for the graph that omits just the column
itself and its two nearest neighbors on each side, enabled
whenever its direct certificate passes. There is a valid
single-active-row input on which **one enabled ordered pair**
costs more than 2⁻⁹⁹, exceeding the entire 2⁻¹³⁸ allowance by
a factor greater than 2³⁹. This is an obstruction to that proof
choice. The proof makes no claim that Akita fails. The costly
pair can be removed on the event used for the lower bound,
with both affected rows still certified and no change in q₀.

For a given graph the infimum in (45) is the actual expected
number of enabled ordered pairs with combined response energy
at least 58302. There is a strictly increasing weight that
approaches this count with arbitrarily small positive error.
At exact equality the attainment condition in the linked
proof matters.

Keep the original q₀ and count on D, where the actual profile
bill exceeds it. This is the domain needed by the existing
Lean certificate. Optimize the graph on completed histories,
as permitted in that implication. This is a proof decision,
with no change to nonce selection. Earlier choices and later
choices have different costs. The [remaining inequality (51)](../research/akita-completeness/original/diagnostics/band_rows.md#an-explicit-count-between-two-computable-bounds)
is a strict bound on the joint mean of D and the minimum
count. It covers rank-deficient histories. Its proof remains
open. No term has been moved from the pair allowance to (33).
No field of `Retained.Estimates` has been filled.

Use the upper count U from the ten row tests for the next
estimate. For example with U the sum over rows, the following
single sum suffices by partitioning its positive integer values.

    ∑_{h=0}^{17} 2^(h+1) Pr[D, 2^h ≤ U < 2^(h+1)] < 2⁻¹³⁸.

Here U ≤ 512·511. Whenever this upper test is close, use the
exact count and avoid rounding a whole range upward. Retain
the same earlier observation when estimating both factors.
The previous unconditional pair comparison cannot substitute
for their joint mass. Even proving the pair estimate leaves
the original separate requirement (33) and downstream estimates.

## Evidence by commit

| Commit | Rows | Verified outcome |
|---|---:|---|
| b1604ea23 | 140–142 | [Actual input and L₁ mask count](../research/akita-completeness/original/diagnostics/band_pair.md). Every shared tape is allowed in the first bound. |
| 500d72b58 | 143–145 | [Enabled lower bound and deletion](../research/akita-completeness/original/diagnostics/band_edges.md). Marginal tape exposures, no joint resampling. |
| 73a2e61e0 | 146–148 | [Infimum and gated count](../research/akita-completeness/original/diagnostics/band_fit.md). Exact comparison of 72 graphs on 625 reduced affine laws. |
| 0e9c77743 | 149–151 | [Ten tests and row counts](../research/akita-completeness/original/diagnostics/band_rows.md). Four physical replays, independent full row checks and an arithmetic control. |

The first pilot missed a compression source at X₁ column 192.
The two totals were 23363 and 22916. The corrected support
restriction on row 109 gives 32833 and 32478. This prompted
the explicit suffix and tap enumeration.

Row 143 misstated the baseline in a separate pilot.
It used F(0) in the per-column maximum bound of band_edges.md.
To reproduce it, use a grid density factor of one, replace
4950 by zero and sum the same integer excess terms in
`_expectation`. The ceilings of the two grid means are
816268197013 at zero and 390100287123 at 4950. Neither
includes the field comparison. The accepted integer calculation
at 4950 with the field density factor bounds the unnormalized
good mean by 390100410554. The endpoint interpolation was also
prototyped with floating arithmetic. All 3899756 accepted
inequalities were checked with integers.

The physical replays are diagnostics. Even the dense trace,
where the minimum before gating is 108335 hits, passes the
direct price test. There is no prior estimate from observing
these four traces. The probabilities in (47) and (48) use
written support, field and tape arguments and exact numerical
checks. Those instantiations have not been formalized.

## Checks

[EntropyScope](../research/akita-completeness/original/diagnostics/EntropyScope.lean.in)
checks the implication from one enabled pair and the three
probability factors. [BandScope](../research/akita-completeness/original/diagnostics/BandScope.lean.in)
checks the raw floor, the strictly increasing construction,
strict equivalence for exact bands, the gated transfer to
(18), the implication from the centered table inequalities
and the mean comparison. Those theorems take their stated
layout, certificate and probability hypotheses. No public
declaration or stock source changed.

The [incremental verification method](l3-entropy.md#lean-verification)
used Lean 4.36.0. Prepared inputs matched all 125 pinned
module sources. OverflowLaw and EntropyLaw were rebuilt.
The unchanged target and comparator controls ran. Each of
49 printed dependency reports, 48 private, stayed within
propext, Classical.choice and Quot.sound. The private checks
are separate from the sweep of 2854 declarations. Both
runs of the ArkLib validation covered 28354 declarations
in 1506 modules. Ruff checks and formatting passed for the
six Python files. The no-comments review found no flags.

From the fork root the library command and 11 replay sections
below were run. Use a fresh output path. The replay passed all
25 programs. The last command gives the cold alternative to
the incremental Lean run. It was not run cold in this session.

```sh
./scripts/validate.sh --axioms
cd research/akita-completeness/original
work=$(mktemp -d)
python3 -B replay.py "$work/replay" --jobs 3 \
  --section band_pair --section mask_moment --section residual_price \
  --section mask_relations --section joint_entropy --section physical_traces \
  --section uniform_images --section signed_shifts --section shared_images \
  --section entropy_rank --section entropy_measure
python3 -I -B check.py "$work/checked" --all --jobs 6
```

The original protocol, proof size of 73,231 bytes, setup,
parameters, filter, norm caps, first-passing law and L4–L6
accounting are unchanged. No push or pull request was made.
