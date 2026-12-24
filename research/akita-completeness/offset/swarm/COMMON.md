# Swarm common brief (base commit efbd142fd, branch akita-offset-completeness)

## Goal
Quang Dao, author of the Akita polynomial commitment scheme (ePrint 2026/1983), asked for a rigorous replacement of the paper's heuristic completeness argument with no proof-size penalty. We have an edited protocol (variant F′ with public offsets, prover policy P_256, configuration C1) and two paper proofs. The owner's bar: the edit ships only if it is proved complete and sound. This swarm closes what is still open so the result can go to the author. False reassurance is the worst outcome. A proved defect is a good result.

## Where things are
- Worktree: /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness, directory research/akita-completeness/offset/ (called offset/ below).
- The two proofs: offset/completeness-final.md, offset/soundness-final.md. Scripts in offset/completeness-final/, offset/soundness-final/, offset/fixes-final/.
- Reviews so far: offset/referee-final.md, offset/referee-constants.md, offset/referee-fixes.md, offset/fixes-final/CHANGES.md.
- Lean: offset/lean/OffsetDigits.lean. Check from research/akita-completeness/ with
  MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh <file>
- Older archive, read-only: /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-l3-column-marginal/research/akita-completeness
- Paper text: /Users/nicostudio/develop/Nightstream/external/akita-completeness-research/refs/akita.txt (akita.pdf beside it).
- Akita code at revision 999b59f0: /tmp/akita-w2/akita (has a local planner patch and extra examples; READ-ONLY for you; `git show HEAD:path` gives unpatched source). If you must build or change code, make your own git worktree: `git -C /tmp/akita-w2/akita worktree add /tmp/akita-swarm/<your-id> HEAD` and work only there. Builds are heavy and other workers build too: use `cargo build -j 4`, release mode for prover runs, `RUST_MIN_STACK=268435456` for 30-variable runs.

## Rules
- Write only inside offset/swarm/<your-id>/ (and your own /tmp/akita-swarm/<your-id> if you build). Your report is offset/swarm/<your-id>/report.md. Do not edit the two proof documents or any other existing file: propose exact text changes in your report instead. Do not touch manifest.sha256.
- No commit in the research worktree, no push, no PR, no spawning agents, no network queries about this project.
- Label every claim: [Lean], [exact], [run], [read], [argued], [guess]. Do not write [argued] where a computation or proof is possible.
- A possible error in the paper, the two proofs or an earlier note goes at the top of your report and hand-back.
- Record in your report: base commit efbd142fd, the Akita revision, and exact commands with exit codes.
- Stay inside your slice. Other workers cover the other slices.

## Hand-back
First line: PASS, ISSUES or BLOCKED. Then every issue you can prove, one line each with evidence. Then what you did not check. Keep it short; details go in report.md.
