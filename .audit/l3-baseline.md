# Direct L3 baseline and obstruction

Starting revision `b1170ba61` on `akita-offset-completeness`. See the
[research note](../research/akita-completeness/original/diagnostics/direct_baseline.md)
and [decisions](l3-baseline.tsv). All changes are private diagnostics,
the status correction and this record. No changes to the prover,
verifier, setup, acceptance, budgets or 73,231-byte row.

## Scope

* The [graph accounting](../research/akita-completeness/original/RESULTS.md)
  requires both the surviving edge and the residual history bounds.
  The earlier summary omitted the second expense. Both remain open.
* The direct argument guarantees a saving of q^(−1310760)/40 on every
  input. It is essentially zero. The stock setup event, all primary
  images, the selected opening and the first-passing transfer are
  checked in Lean. The bound on the fresh price uses written arguments
  and integer checks. None of the four fields in Retained.Estimates
  was discharged.
* The saturation obstruction is conditional on the first replay up
  to the L2 draw. It averages all supports and signs there. The
  256-vector comparison is a different experiment with fixed supports.
  Neither estimates the mass of the earlier history. The dense replay
  was already excluded in the graph route.
* Review caught an address error in the preliminary illustrative prices.
  The final script cross-checks the two physical low rows with both
  original source cells. Its aggregate moment proof uses no such row
  lookup. The preliminary 6.54 and 13.52 values are superseded.
* The cap sensitivity calculation includes slack, renewal of the retry
  floor for each hypothetical cap, and conservative scaling of the
  remaining stage assumptions. It does not change the original theorem.

## Evidence

The ArkLib run `./scripts/validate.sh --axioms` passed with 28354
declarations in 1506 modules. Original prepared sources matched the
cached build. OverflowLaw and EntropyLaw were rebuilt, with the
original comparator reporting the target open. The scope audit had
147 reports. The transitive stock sweep passed for 2854 declarations
in 125 modules. Six frozen digests match. DirectBaseline is outside
that sweep. Its nine separate reports allow only propext,
Classical.choice and Quot.sound. Local logs are in /tmp/l3base,
including audit/log, validate.log and DirectBaseline.log.

From the original directory the table commands in the note recomputed
both arrays exactly. The output files of the diagnostics have these
SHA-256 digests including the final newline.

| Command | Digest |
| --- | --- |
| `python3 -I -B diagnostics/direct_baseline.py` | `6ef5b37bd8f4018dc3bf562672822439169e686fca47e96d01001c689a0bd662` |
| `python3 -I -B diagnostics/low_ceiling.py` | `23e542c1017968b29ad5c30e517aeba15cc0652ec5a4bda9f8f45cc57b356fdd` |
| `lean -j2 -DautoImplicit=false -DwarningAsError=true diagnostics/DirectBaseline.lean` | `d16546730d681597de987f8797d2c714c03628197e899cf8dde72ba922f03fdf` |

## Exploration and review

At 04:42 UTC the exploratory linear program in local
`/tmp/l3base/opt.py` searched for the middle and high coefficients
at several active cell counts and offsets. For each d it minimized
A + ∑ cₜ Pₜ with b,c ≥ 0 subject to the 256 · 9 inequalities in the
[paired comparison](../research/akita-completeness/original/diagnostics/direct_baseline.md#bounding-every-such-pair).
The 30-cell fit gave prices near .762 at d = 224, .790 at d = 448,
4.24 at d = 14560 and 7.54 at d = 20000. This motivated separating
the guaranteed low-offset event from the investigation of ordinary
offsets. I kept the full count of 30 so the calculation works for
arbitrary packed inputs. Smaller counts would require a separate
activity argument. I retained the fitted coefficients and rechecked
all the inequalities with exact arithmetic, recomputing A. The
floating-point optimizer is unnecessary for verification.

For the TSV, rows 3 and 6 use the verification record above as well
as their source pointers. Row 7 uses the same record and the
[exact cap calculation](../research/akita-completeness/original/diagnostics/direct_baseline.py).
The companion logs under /tmp/l3base are validate.log and audit/log
for row 3, verified.log and repeat.log for row 6, and baseline.log
and DirectBaseline.log for row 7. The committed digests allow
comparison after those temporary logs are gone. Both full replays
agreed byte for byte. The comment review found no changes to make.
