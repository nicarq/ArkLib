# Common brief for the Lean slices (base commit 1271752bf, branch akita-offset-completeness)

## Goal
Quang Dao, author of the Akita polynomial commitment scheme (ePrint 2026/1983), asked for a rigorous replacement of the paper's heuristic completeness argument. The owner's bar: we write back only when the claim is proved in Lean. The paper's heuristic concerns the witness distribution across folds, which is the abort analysis: Theorem 8.1 of offset/completeness-final.md. The target is `AbortBound C1Model` of offset/lean-plan/Target.lean, with every number checked by Lean. Each slice proves one part as Lean theorems with no `sorry`.

## Read first
- offset/lean-plan/PLAN.md in full (target, dependency table, slice list, kernel limits found), offset/lean-plan/Target.lean, offset/lean-plan/PackedConv.lean (the packed-convolution technique that passed in the kernel).
- Existing Lean: offset/lean/OffsetDigits.lean, offset/swarm/s15-lean-probability/Chain.lean, offset/swarm/s16-lean-algebra/Accept.lean.
- The mathematics of your slice: offset/completeness-final.md and the appendix your slice names (completeness-v2.md, hr.md, completeness.md, and the read-only archive /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-l3-column-marginal/research/akita-completeness: admissionlaw/, carry/, l5scope/).
- Certified numbers and how each row is computed: offset/swarm/s19-rigorous-numerics/report.md.

## Paths and checking
- Worktree /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness, directory research/akita-completeness/offset/ (called offset/).
- Check from research/akita-completeness/ with
  MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/<File>.lean
  Lean 4.36.0, Mathlib as pinned by ArkLib, warnings are errors. A file may not import another file of this folder unless the check script supports it: look at lean-check.sh first; if it checks single files only, restate the few definitions you need (identical text) and say so.
- Several workers run Lean at once. Keep one check running at a time and do not start a check you expect to take over an hour without first measuring a smaller instance.

## Rules
- Write only offset/lean-plan/<YourFile>.lean, its check log, and helper scripts under offset/lean-plan/<your-slice>/. Do not edit any other file. No commit, no push, no agents, no network.
- No `sorry`, no `axiom`, no `native_decide`, no `Lean.ofReduceBool`. End the file with `#print axioms` for every main theorem; only propext, Classical.choice, Quot.sound may appear.
- State every theorem so that it is the paper proof's statement, not an easier neighbour. Where the paper statement is too informal, choose the precise statement, and say what you chose and why the paper's use of it is still justified. Where a weaker bound is easier, you may prove it only if you say so and give the resulting number: the abort bound has slack (B^256 stays below 2^-164 for any B <= 0.64; the proved B is 0.4515), so rows may lose up to 0.18 in total, shared across all slices: ask for no more than 0.02 without flagging it.
- If you find an error in the paper proof or its appendices, that is the most valuable result: put it first with the false step.
- Never report a theorem as checked that Lean did not accept. Give the exit code.

## Hand-back (text; the harness may refuse a report file)
First line PASS, PARTIAL or BLOCKED. Then: every theorem statement that Lean accepted (names and one-line meaning); what the slice still needs and why; the numbers you proved against the numbers the paper proof uses; any error found; the check command, exit code, wall time, and the axioms printed.

## Addendum for the second batch (base commit c18390b2f)
- Finished and checked: `Bernstein.lean` (one-sided Bernstein, measure bridge, three tails with variance and range inputs as hypotheses), `TopRows.lean` (hr.md Lemmas 3.1, 3.4, 3.5), `Model.lean` (C1 fold-chain model; `C1.abortBoundIdeal_of_rows` takes the twelve `Row…` bounds and `RowPow`). Reports: offset/lean-plan/reports/slice02-toprows.md and slice04-model.md. Read slice04-model.md in full: it lists the `Row…` interfaces your slice must feed.
- `Model.lean` is generated from offset/lean-plan/model/part*.lean by model/build.sh. Do not edit either. If your row is one of the `Row…` predicates, aim to prove that exact predicate: restate the needed definitions with identical text (copy with a script, as model/build.sh does) and prove `Row… <table value>`. If you cannot reach the exact predicate, prove the mathematical core over abstract finite laws and state precisely the remaining link to the `Row…` predicate.
- If a `Row…` predicate is false or unprovable as the model states it (wrong convention, missing hypothesis, too strong a quantifier), say so first with the reason and the corrected statement. Do not weaken silently.
- The thresholds e4, e5, θ5, xT are free in the assembly. Use the values of completeness-final.md and print the exact rationals you used, so that all slices agree.
- Still running in this folder: `Pi3Rows.lean` (pi3/), `Filter.lean` (filter/). Do not touch them.
