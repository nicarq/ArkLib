# Equation (8) audit

Continuation of akita-offset-completeness at fcdde816f. The request
began at 15:31:18 UTC on 2026-12-29. [Rows 84 onward](l3-backward.tsv)
record the work. The local implementation commits are b85024d51,
be788419a, f8f107cd7 and b5d0df47b.

[The argument](../research/akita-completeness/original/diagnostics/joint.md)
separates the scoped Lean theorems, the written rank and tail estimates,
and examples evaluated by exact arithmetic. The exact price on the
remaining histories is still uncontrolled.
A strict bound on the profile mean would suffice.
No original Retained.Estimates field or Stock.Challenge is claimed.

## Decisions checked against the run

* Row 84 preserves the stock outcome and uncovered price. The earlier
  coverage test still needs its separate original hypotheses.
* Row 85 characterizes a failure of (8) by an everywhere dominated
  density, including equality. No additive reserve is used in that
  equivalence. Removing rare histories uses the stricter remaining
  threshold. Lean initially tried to reduce the very large History
  enumeration. Keeping the local definitions opaque while applying
  generic lemmas resolved the recursion errors. No recursion limit
  or axiom was added.
* Rows 86–87 compare a 33² alphabet with 961 possible projected
  coefficients, retaining both opening rows and a 16-column packet.
  The former count exceeds one at rank 1024. Grid and parity moment
  pilots used floating-point searches only to select tests. The
  final thresholds use integer comparisons. A first energy pilot
  used contiguous cells for the T₁ packet. The actual checker takes
  stride two and checks the width and row layout. An initial file
  length assertion also counted zero padding absent from the trace.
  Both fixes precede the reported evidence. The decision between
  a quadratic score and a tail score also used a floating-point
  pilot. At residuals 48000 for a single cell and 42500 for a
  pair, a quadratic with coefficient 3.5 gave .8696 and .8219
  in table units divided by 10⁹. The three-quarter tail exponent
  gave .8535 and .8025 with the same exploratory 170-bit charge
  per 80 columns. It also admitted a telescoping proof. These
  comparisons selected a family. The final tests use 176 bits,
  an integer tail score and a common moment bound of four.
* Rows 88–89 use an independent set decomposition on each affine
  leaf, and isolate one masked source at a time. Whole tiles and
  split tiles have different costs. No joint independence across
  sets or postselection on the common good event is used.
* Row 90 checks the Lean chain and arithmetic. Row 91 compares the
  marginal relaxation and the actual affine sum projection. The
  initial request for a 166-bit bound was too strong for t = 2,
  and for a = 4 with t = 1. The final calculation uses 161 bits
  with a ≥ 5 in the t = 1 branch. The other low-rank cases remain
  subject to the actual affine offsets. A fully fixed matching
  packet may cost one on its leaf.

## Reproduction

From the fork root run `./scripts/validate.sh --axioms` for ArkLib.
From research/akita-completeness/original run the following commands
with a fresh output directory. The final joint section was rerun
after adding the affine comparison.

```sh
out=$(mktemp -d)
python3 -B universal/marginal.py
python3 -B universal/grouped.py
python3 -B replay.py "$out/replay" --jobs 3 --section joint_entropy \
  --section entropy_rank --section entropy_measure --section physical_traces
ruff check diagnostics/joint_*.py replay.py
ruff format --check diagnostics/joint_*.py replay.py
python3 -B check.py "$out/check" --jobs 2
```

The last command describes a fresh standalone check. This run used
the [incremental driver](l3-entropy.md#lean-verification) with the
same pinned, previously checked dependencies. It compared prepared
module sources, rebuilt OverflowLaw and EntropyLaw, ran the frozen
statement and negative controls, and compiled the private bridge
with warningAsError enabled and autoImplicit disabled.
The scoped declarations are audited separately from the module sweep.
No production Lean source changed. The no-comments reviews covered
the scoped diff through f8f107cd7 and the delta to b5d0df47b.

Observed validation results

```text
axiomsweep: 28354 declarations across 1506 modules under #[ArkLib]
All requested validation checks passed.
changed local inputs []
Built 2 modules
The target is open. Comparator controls passed.
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
125 modules 2854 declarations
18 scoped reports with propext, Classical.choice and Quot.sound
tail_score
equation_eight_of_profile
equation_eight_iff
equation_eight_of_core
equation_four_of_eight
exact_of_equation_four
equation_four_of_exact_lt
event_entropy
equation_two_of_two_entropy_bounds
mask_entropy_iff
eligible_of_quantile
quantile_of_eligible
equation_two_of_quantiles
equation_four_iff_entropy
equation_two_of_entropy
equation_one_remainder
response_of_exact
challenge_of_response
checked entropy_measure
checked entropy_rank
checked physical_traces
checked joint_entropy
Passed arithmetic and fixture checks. The response bound remains open.
```

Selected output from the final joint replay

```text
other packets [(14, 336), (15, 112)] joint rank loss below 2^-268
residual 48500 43700 (496362288304, 32)
residual 48550 43750 (500606663296, 32)
forced lower bounds [(19, 172032), (20, 258048)]
dense score 2127 direct 285667130122 residual (1065468007551, 64)
dense-lift score 269592 direct 19495254273627 residual (12738305371970, 256)
shift score 92 direct 168949851 residual (9725654243, 4)
shift-lift score 43256 direct 945110433702 residual (549081417029, 48)
block-315 score 811 direct 25130889895 residual (108990027833, 12)
whole [(1, 30250, 72), (2, 30100, 72), (4, 29800, 72), (8, 29300, 60), (16, 28150, 60), (32, 26200, 48), (64, 21500, 36)]
split [(1, 28800, 60), (2, 28650, 60), (4, 28300, 60), (8, 27650, 48), (16, 27050, 48), (32, 24800, 40), (64, 19550, 28)]
half [(2, 29700, 60), (4, 29450, 60), (8, 28900, 60), (16, 27650, 48), (32, 25350, 48), (64, 21400, 32)]
reduced coupling 246 best affine line 73 sum fibers 16
marginal comparison [504356222784, 639289794240, 556867713056] profile multiple down 7
affine comparison 55680 simultaneous near hits below 2^-165
dense caps 63870 mean up 44305 whole (15948697088000, 128) split (16195232801128, 128)
shift caps 15034 mean up 9753 whole (26323648646, 18) split (68347237264, 18)
response bounds [(4, 31, 95659), (8, 62, 76628), (10, 72, 68501), (12, 75, 63382), (14, 75, 61125)]
dense active 242 max source score 2142 transport excess 42300 violations 196
shift active 242 max source score 0 transport excess -24719 violations 0
```
