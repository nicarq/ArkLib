# Changes of 25 December 2026: Lean slices, exact filter, inner-offset implementation

This list has one entry for each change made to the four documents after the Lean work (`offset/lean-plan/`), the exact-filter referee (s23) and the inner-offset implementation (s22). `CF` is `offset/completeness-final.md`, `SF` is `offset/soundness-final.md`, `spec` is `offset/swarm/s20-normative-spec/spec.md`, `README` is `offset/README.md`.

Labels: [Lean] accepted by Lean in the file named. [exact] exact arithmetic redone for this revision. [run] a program ran, or a stored log was read. [read] text or code that was opened. [argued] a written argument with no machine check.

Files edited: CF, SF, spec, README (status section only). No Lean file, script or log was edited. `hr.md` and `completeness-v2.md` were not edited; their corrections are recorded in CF Section 7.

The `manifest.sha256` entries for the four edited files are now stale, and this file has no entry. The brief directed these edits and did not ask for the manifest to change, so it was not changed.

## Read first: statements of the earlier documents that the new results contradict

1. **"Bernstein's inequality is cited and not formalised."** It is now proved in Lean (`lean-plan/Bernstein.lean`: `bernstein_piD`, `bernstein_two_blocks`, `tail_LF_le`, `tail_5_le`, `tail_T_le`) [Lean]. Fixed in CF Verdict, Section 7, Theorem 8.1 premises, Section 9.
2. **"Every numeric row bound is a hypothesis in Lean."** All thirteen row statements are now accepted by Lean in separate files [Lean]. Fixed in CF "Lean status", Section 9.
3. **"The full edit has never run as one piece", "the inner offsets are not implemented", "no proof with inner offsets exists".** The edit without the exact filter runs as one patch at 30 variables on C1 [run: s22]. Fixed in CF (implementation status, Lemma 3.2 check, Theorem 3.10, Section 9), SF (header, Section 0, Section 3, Section 11.3), spec (top, Part C), README.
4. **The rows that cite g_k and the law on the inner set as established.** They need a counting premise on the band of undecided candidates (`AnnulusOne`, `lean-plan/Filter.lean`) that is not proved. The earlier row table and B ≤ 0.451487605665 are therefore conditional for the coded (sandwich) filter. For the exact filter they are not needed. Fixed in CF 1.3, L11, Section 7, Theorem 8.1.
5. **Table entry T_5in energy 0.001466622266** is not reachable from the rounded inputs as cited (slice12). **Table entry T_4in 0.089525291961** is reached only from the exact inputs, not the displayed rounded ones (slice05). Noted in CF Section 7, corrections 2 and 3.
6. **HR Lemma 3.4 as stated omits the legality indicator** (slice02). `hr.md` is not in the edit list, so the correction is in CF Section 7, correction 1.
7. **spec said "Nothing here is implemented" and "Lean: only the digit laws".** Both superseded, with dated notes.
8. **The earlier verifier-time guess of 5 to 10%** (spec Part C) is wrong: 46 ms against 8 ms [run: s22].
9. **A discrepancy in s22's own report, not in the documents.** It says sum-check draws at `akita-sumcheck/src/proof_stream.rs:499` and `:641` bypass the field-pool restart. Those lines are inside the `#[cfg(test)]` module that starts at line 346 [read]. CF Section 9 and SF 11.3 say so.

## 1. Lean status (CF)

- **New top-level section "Lean status"**, before Section 0. Status wording as required: all thirteen row statements and the derivation are accepted by Lean in separate files; `theorem81` (`offset/lean-plan/Theorem81.lean`, `assembly/check.sh`) is accepted with two row hypotheses, each proved in its own file (`L3Row.lean`, `L5Link.lean`); the single-chain check that removes them is in progress and its result is recorded in `offset/lean-plan/assembly/` when done. The section gives the theorem verbatim, the statement in words, the two hypotheses with their files, a table of the thirteen statements and the derivation, the scope and a five-point trust boundary. Reason: the task. [Lean; read: `assembly/check.sh`, slice reports]
- **Scope stated.** The Lean statement is the abort bound (Theorem 8.1) for a Lean model of the fold chain with the exact filter. Acceptance (Theorem 3.10) remains a written proof with machine-checked algebra (`Accept.lean`).
- **Trust boundary stated.** Hash functions as independent random functions; abstract message contents and the absorb-count hypothesis; model-versus-code fidelity by run-based audits only; the exact filter is not implemented; the request is non-adaptive.
- **New Section 0.2 "Changes after the Lean slices"**: a table of the changes below.
- **Verdict**: new bullet "Filter and Lean". "Not covered" no longer lists Bernstein as unformalised.
- **Theorem 8.1**: premises (law on O = {ρ ≤ 13}, filter trust premise, Bernstein in Lean), protocol line (E7, R12), the B^256 table row, a "Filter" bullet in the proof, a paragraph "Machine-checked as one statement", a remark on which term dominates.
- **Section 9**: Lean inventory rewritten in two groups; "Not in Lean"; "Assumed" (Bernstein removed, filter premise and wire layout added); "Not proved" (`AnnulusOne`, the single-chain check, the separation bound).
- **Section 10 (files)**: rows for `lean-plan/`, `lean-plan/assembly/`, s22, s23 and this file.

## 2. Exact filter as the main line

Source: `swarm/s23-exact-filter-referee/report.md`, wording list; slices 15, 17, 19, 22, 23.

- **Definition.** At L4, L5 and T a candidate c of the weight-31 ternary shell in Z[X]/(X^128 + 1) is accepted if and only if ρ(c) = max_ω |c(ω)| ≤ 13. No shell element has ρ = 13. SF new section E7; spec new section A15; CF Section 2.1 table row "Challenge filter", Definition A note, Theorem 3.10 table. [argued: s23, for the no-tie fact]
- **R12 (new)** and **R10 extended** to bind the filter definition. SF Section 2, E5; spec A13, A15. All "R1 to R11" and "E0 to E6" became "R1 to R12" and "E0 to E7" in CF and SF.
- **CF 1.3 and L11.** The mask law is now the law on O = {ρ ≤ 13} from `lean-plan/MaskLawExact.lean` (`maskLawExact_L4`, `_L5`, `_T`, `outerMasks_isotropic`), with g = 1 − 2^-79 and no annulus premise. The sandwich form is kept and marked conditional. [Lean]
- **CF Section 7, row table reprinted** with two columns: earlier (sandwich filter) and exact filter (Lean-proved). Rows that change: T_5in energy 0.001466622266 → 0.0010581299; T_5in range 0.229019266418 → 0.17398; T_5ex 0.000441711531 → 0.000015239. All other rows are the same. B ≤ 0.451487605665 → B_exact = 0.395613374350 (`chain_le`). [Lean]
- **B_exact^256 ≤ 2^-342.486** [exact: 395613374350^256000·2^342486 ≤ 10^3072000, and the same test fails at 342487]. Smallest N with B_exact^N ≤ 2^-128 is 96 (was 112) [exact].
- **Headline ε unchanged: below 2^-162.05.** ε_pow is more than 99.9% of ε(0); B^256 is below 2^-293 with either B. Lean checks ≤ 2^(-162.05) (`eps_le_rpow'`, `epsExact_le_rpow`). CF Numbers, Section 7, Theorem 8.1.
- **Sandwich filter kept as a conditional alternative**, in CF Section 7 ("The sandwich-filter statement is conditional") and CF 1.3. The s19 certificate paragraph is scoped to the sandwich column.
- **SF Section 3 table, P14, P17, P18, Section 9, 7.5, Assembly.** Extraction condition E1 re-checked for the exact family (cardinality from Theorem H.2 by inclusion; invertible differences as for any subset of the shell). The title of P17 changed from "ε_int(sch') = ε_int(sch)" to "ε_int(sch') ≤ ε_int(sch), with the same bracket": three fold terms can only fall. The bracket 2^−114.4809 to 2^−114.4793 and every other number are unchanged. The radii 64·13²·S_max use only ρ(c) ≤ 13, which the exact filter gives by definition; Theorem H.1 is no longer the source. [argued: s23]
- **SF Section 11.** New trust premise (the implemented predicate equals {ρ ≤ 13} on the shell). The separation bound 792^-63 is argued and not in Lean. No run exercises the exact branch. The 47 vectors of `lean-plan/annulus/witness.json` are test vectors.
- **SF Section 13, item 9 (new finding for the author).** Three accepted families: the paper's predicate (ε = 4, r = 124), the code's (`eps_root` = 1, r = 31, `op_norm.rs:218`), and the code header's exact statement (`op_norm.rs:1, 10`). The code's accepted set is not invariant under X^v. [read, run: s23]
- **SF header, Names, Sources, change note, 11.1, 11.2, Section 12.** Third component of the edit; definitions of ρ, shell, exact family, published family; rows for s22 and s23; pointer to `lean-plan/` (not used by the soundness proof).

## 3. Defects fixed in place

Each has a note in CF at the place named. Entries 1 to 7 are the numbered "Corrections to the written proofs" of CF Section 7. None changes a row value of the earlier table.

| # | Defect | Source | Where fixed | What changed |
|---|---|---|---|---|
| 1 | HR Lemma 3.4 omits the legality indicator | slice02 | CF Section 7, correction 1 (`hr.md` not edited) | read Lemma 3.4 with the indicator, as a sub-probability expectation; Lean proves that form (`TopRows.top_rows_bound`); π_3 unchanged |
| 2 | T_5in energy 0.001466622266 is not reachable from the rounded inputs | slice12 | CF Section 7, correction 2 | the gap (1.1·10^-9 from the rounded inputs) is stated; the main line uses the exact-filter value 0.0010581299, Lean-proved; the old entry stays in the sandwich column |
| 3 | T_4in 0.089525291961 follows from the exact inputs only | slice05 | CF Section 7, correction 3 | the rounded inputs give about 0.08952529255, above the entry; the row is taken from Lean, which proves the entry with sharper inputs (slack about 9.3·10^-13) |
| 4 | "independent" should read "uncorrelated" in Lemma 5.4 Step 5c | slice05 | CF Section 7, correction 4 | wording |
| 5 | T_Tin needs the union bound, 9·10^-18 | slice12 | CF Section 7, correction 5 | Lean proves the row by a union bound over 4,096 attempts, 9·10^-18 against the written 1.2·10^-18; the table's 10^-12 holds |
| 6 | Where 896 comes from | slice23 | CF Section 7, correction 6 | 896 = 4·224 (four top cells per position, each of logical weight 224) is stated, with the Minkowski step |
| 7 | The field rows of S_5 rotate with the position | slice23 | CF L9 and Section 7, correction 7 | the order is not fixed; the law is the same once rows are indexed by digit class; `hr.md` has no numbered Lemma 4.3, and the Lean statement under that label is `RangeLink` |
| 8 | The capped sampler is sequential | slice13 | CF Lemma 1.1 step 2; Section 2.1 samplers row | `Samp.seqCap_eq`, `Samp.seqBlocks_bal` cited |
| 9 | The absorb count of Lemma 1.2 is a code fact, not a theorem | slice18 | CF, paragraph after Lemma 1.2 | stated as a hypothesis of the Lean model (`len_le`, `WireR.countX`) |
| 10 | Freshness of the response offsets | slice21 | CF Lemma 1.1 remarks | `WireR0.sepW`, `sepX`, `winPre_congr` cited |
| 11 | p > 0 figures were for the sandwich filter | slice19 | CF, the "p > 0" note | the exact-filter figures p ≥ 0.018782 at L4 and p ≥ 0.014346 at T are added |

## 4. O10 closed, two more choices, implementation status

Source: `swarm/s22-inner-offsets/report.md` and `o10-formulas.txt`.

- **SF Section 2.1** retitled "Specification choices: closed and open". O10 is CLOSED with the full formulas: index and length of u_t, u_e (trace and packing levels), u_F1, u_F2, u_H1, u_H2; the C1 lengths; the nine verifier shifts with their signs. [run: s22]
- **Two more choices closed there**: the own-group rule (which groups carry u_t, u_F1, u_F2, u_e, u_H1, u_H2 and with which tag) and the challenge and basis of row (102′). SF E0 (group field), E3 and R3 point to them.
- **Not fixed outside C1** is listed: chunked witness not run; a chain with other than two maps is rejected; other fields get no inner offsets.
- **spec A2 and B9**: the same formulas; B9 marked CLOSED with answers to its five open points. B11: note on where the implementation takes E_h.
- **CF Section 2.1 "Byte-level choices"** and Section 9: pointer to SF 2.1.
- **Sizes** [run: s22], unedited / inner offsets zeroed / full edit without the exact filter: 70,788 / 70,760 / 70,726; 70,757 / 70,759 / 70,767; 68,507 / 70,730 / 70,727 (all-zero); 70,715 / 70,746 / 70,758 (dig64). Recorded in CF (Numbers, Section 9), SF (Section 0, 11.3), spec Part C, README. The earlier size sentences are replaced.
- **Verify time** [run: s22]: about 46 ms against 8 ms unedited (16 ms with response offsets only); peak memory about 8.6 GB. Recorded in the same places.
- **Not implemented**, listed in CF Section 9, SF 11.3, spec, README: the exact filter; the restart on a zero tensor factor; the field-pool restart outside `grinded_ext_challenges`; a restart from a real rejection; the digest binding in a real format; C1 through the planner.
- **SF E0**: the three reference-vector tests of s22 are recorded.

## 5. README (status section only)

- "Update of 25 December 2026": items 5 (Lean status, same wording as CF), 6 (exact filter), 7 (implementation). The size sentence is replaced by the s22 figures.

## 6. Numbers checked for consistency

Every changed number was searched in CF, SF and spec. Unchanged and still stated: ε < 2^-162.05; B ≤ 0.451487605665 and 2^-293.693 (now the sandwich column, also a valid bound for the exact filter since B_exact is smaller); N = 256; the C1 caps; ε_int = 2^−114.48 and its bracket; the 35 Module-SIS instances and bits; 619,520 and 245,760 offsets. spec Part C keeps 1/(1 − 0.4515) = 1.83 and adds 1/(1 − 0.3957) = 1.66 for the exact filter.

## 7. Checks run after the edits

- `python3 -I code_facts.py` in `offset/fixes-final/`: exit 0, "all checks passed". Output identical to a run made before the edits.
- `python3 -I code_facts2.py` in `offset/swarm/s13-code-facts/`: exit 0, "79 facts, 145 mutations; every fact holds and every mutation is caught". Output identical to a run made before the edits. This script parses CF; no pattern broke.
- Both outputs were sent to a scratch directory. The stored logs were not overwritten.
- No Lean build was run for this revision. The Lean results are quoted from the slice reports and the stored logs of `lean-plan/`.

## 8. Not reconciled

- `manifest.sha256` is stale for the four edited files.
- `hr.md` and `completeness-v2.md` still carry the defects of Section 3; the corrections live in CF Section 7.
- The single-chain check (`theorem81` without the two row hypotheses) is in progress. The documents claim only the two-hypothesis form.
- The written proofs of the rows were not rewritten for the exact filter. For the exact-filter column the documents rest on the Lean files, and say so.
- The earlier referees (s05, s06) have not read this revision.
- Whether the single-challenge path `grinded_ext_challenge` restarts on a field-pool failure was not checked.
- spec Parts A and B outside A2, A13, A14, A15, B9 and B11 are as s20 wrote them. They still write T_DIG for T_SIDE (same bytes), and items B10 to B16 were not re-audited.
- The exact filter exists in no code. No run is evidence for or against it.
