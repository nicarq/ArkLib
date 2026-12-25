Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS. The four documents now say what was proved, and CHANGES-2.md lists every change with its reason. Both check scripts exit 0. Items I could not reconcile are listed at the end.

All paths below are under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/`.

## Claims in the documents that the Lean results or new runs contradict (all now corrected)

1. **Bernstein "cited and not formalised".** It is proved in `lean-plan/Bernstein.lean`.
2. **"Every numeric row bound is a hypothesis in Lean".** All thirteen row statements are now accepted by Lean in separate files.
3. **"The full edit has never run as one piece" / "inner offsets not implemented".** s22 ran the edit without the exact filter as one patch at 30 variables on C1. The edit with the exact filter has still never run.
4. **Rows citing g_k and the law on the inner set as established.** They need the counting premise `AnnulusOne` (`lean-plan/Filter.lean`), which is unproved. The old row table and B ≤ 0.451487605665 are therefore conditional for the coded (sandwich) filter.
5. **T_5in energy 0.001466622266.** The rounded inputs as cited do not reach it; they give a value 1.1·10^-9 above it (slice12).
6. **T_4in 0.089525291961.** It holds only with the exact inputs; the printed rounded ones give about 0.08952529255 (slice05).
7. **HR Lemma 3.4.** The statement omits the legality indicator (slice02). `hr.md` is outside my edit list, so the correction is in completeness-final.md Section 7.
8. **spec.md "Nothing here is implemented" and "Lean: only the digit laws".** Both superseded with dated notes.
9. **spec.md verifier-time guess of 5 to 10%.** s22 measured about 46 ms against 8 ms.
10. **P17 title in soundness-final.md.** "ε_int(sch') = ε_int(sch)" became "≤, with the same bracket", because the exact family is larger and three fold terms can only fall.
11. **A discrepancy in s22's own report, not in the documents.** It says sum-check draws at `akita-sumcheck/src/proof_stream.rs:499` and `:641` bypass the field-pool restart. Those lines are inside the `#[cfg(test)]` module starting at line 346, so the gap it names is in test code.

## Changes

**completeness-final.md**
- New top-level section "Lean status" with the required status wording, `theorem81` verbatim, the two hypotheses and their files, a table of the thirteen statements plus the derivation, scope, and the five-point trust boundary.
- New Section 0.2 listing the changes after the Lean slices.
- Exact filter is the main line in 1.3, 2.1, Definition A, Theorem 3.10, L11, Section 7 and Theorem 8.1; the sandwich filter is kept as a marked conditional alternative.
- Section 7 row table reprinted with two columns. Rows that change under the exact filter:

  | Row | Old (sandwich) | Exact (Lean) |
  |---|---|---|
  | T_5in energy | 0.001466622266 | 0.0010581299 |
  | T_5in range | 0.229019266418 | 0.17398 |
  | T_5ex | 0.000441711531 | 0.000015239 |
  | B | 0.451487605665 | 0.395613374350 |

- B_exact^256 ≤ 2^-342.486, by an exact integer comparison I ran; the smallest N with B_exact^N ≤ 2^-128 is 96 (was 112).
- Headline ε is unchanged, below 2^-162.05. ε_pow dominates with more than 99.9% of ε(0).
- Seven numbered "Corrections to the written proofs" in Section 7 cover the Lemma 3.4 indicator, T_5in energy, T_4in, "uncorrelated" in Step 5c, the T_Tin union bound of 9·10^-18, 896 = 4·224, and the rotating field rows.
- Other defect notes: the sequential capped sampler (Lemma 1.1), the absorb count as a code fact (after Lemma 1.2), response-offset freshness (Lemma 1.1 remarks), and the p > 0 figures for the exact filter.
- Implementation status, sizes, verify time and Section 9 rewritten from s22.

**soundness-final.md**
- Header, Names, Sources and a second change note now carry the exact filter as a third component of the edit.
- New section E7 (exact filter: rule, no-tie proof, separation bound, precision, consensus, two-sided band, test vectors).
- New R12; R10 and E5 extended to bind the filter definition; R3 now points to the fixed order.
- Section 2.1 retitled "Specification choices: closed and open". O10 is closed with the full formulas of `o10-formulas.txt`, the C1 lengths and the nine verifier shifts. The own-group rule and the challenge and basis of row (102') are closed as well.
- Section 3 table, P14 (extraction condition E1 re-checked for the exact family), P17, P18, Assembly, 7.5 and Section 9 follow the referee's wording list.
- Section 11 gains the filter trust premise and the items not established (separation bound not in Lean, no run of the exact branch).
- 11.3 records the s22 run, the size table, verify time of 46 ms against 8 ms (16 ms with response offsets only), peak memory of 8.6 GB, and the triggers not implemented.
- 11.1, 11.2 and Section 12 gain rows for s22, s23 and `lean-plan/`.
- Section 13 gains item 9: three different accepted families (paper, code, code header), and the code's set is not invariant under X^v.

**swarm/s20-normative-spec/spec.md**
- Dated revision note at the top.
- A2 carries the O10 formulas and the own-group rule.
- A13 binds the filter; A14 has a note on the ε_int figures.
- New A15 (exact filter and R12).
- B9 is marked closed with answers to its five points and the shifts; B11 has a note on where the implementation takes E_h.
- Part C gains item 8, the measured sizes and verify time, 1/(1 − 0.3957) = 1.66 expected root phases, and the Lean and implementation status.

**README.md** (status section only): "Update of 25 December 2026" items 5 to 7 and the size sentence.

**fixes-final/CHANGES-2.md** is new: every change with its reason, labels, the defect table, checks and open items.

## Script exit codes after the edits

- `python3 -I code_facts.py` in `fixes-final/`: exit 0, "all checks passed".
- `python3 -I code_facts2.py` in `swarm/s13-code-facts/`: exit 0, "79 facts, 145 mutations; every fact holds and every mutation is caught".

Both outputs are byte-identical to runs I made before editing, so no pattern broke. Output went to `/tmp/akita-docs-check/`; the stored logs were not overwritten. I ran no Lean build; Lean results are quoted from the slice reports and stored logs.

## Not reconciled

- **Manifest.** `manifest.sha256` (in `research/akita-completeness/`) is now stale for the four edited files and has no entry for CHANGES-2.md. I did not touch it.
- **Archived notes.** `hr.md` and `completeness-v2.md` still carry the defects; the corrections live only in completeness-final.md Section 7.
- **Single-chain check.** It is still in progress. The documents claim only the two-hypothesis `theorem81`.
- **Written row proofs.** They were not rewritten for the exact filter. The exact-filter column rests on the Lean files, and the documents say so.
- **Separation bound.** 792^-63 and the no-tie fact are argued by s23 and are not in Lean.
- **Exact filter.** It exists in no code, and vectors with ρ just above 13 do not exist.
- **Restart path.** Whether the single-challenge path `grinded_ext_challenge` restarts on a field-pool failure was not checked.
- **spec.md.** Outside A2, A13 to A15, B9 and B11 it is as s20 wrote it. It still writes T_DIG for T_SIDE (same bytes), and B10 to B16 were not re-audited.
- **Referees.** s05 and s06 have not read this revision.
- **Working tree.** Uncommitted changes under `lean-plan/` (Theorem81.lean, assembly/build.py, check.sh and untracked files) are not mine and I left them alone. Nothing was committed or pushed.
