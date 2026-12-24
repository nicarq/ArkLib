Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

No error found in the probability skeleton of completeness-final.md or in the parts of completeness-v2.md it cites. Every lemma in the slice is machine-checked over finite probability spaces. `report.md` was NOT written: the harness refused the file write, so this hand-back is the full report.

Base commit efbd142fd. Akita revision 999b59f0 (not used; nothing built). Lean 4.36.0 with the ArkLib Mathlib.

## Possible errors
None.

## Findings (informal statements and limits)
1. **Bernstein is the binding tail and is not in Lean.** [read] `completeness-v2/v2.log` prints "Bernstein tail 1.049e-03" at L5 entry and 2.189e-21 at T (10.61 sd, where Cantelli would give about 8.8e-3). Rows T_5in (energy) and T_Tin rest on Bernstein, which is cited. Cantelli alone carries only V2 Lemma 5.4 Steps 3 and 6, and possibly the tail_LF branch.
2. **Ratio form, the sup over masks.** [Lean, under a chosen hypothesis] "sup_{masks} E_{o,Φ}[f | A′_h, S_h, masks]" needs an attempt to split as (m, o), with o independent of m and A′ reading only m. The document keys o^(h) at a prefix containing the accepted proof-of-work counter, so o is undefined when the search fails. The statement holds once o is defined as an independent uniform value in that case; hypothesis (i) implies this but does not say it. [argued] Proposed text for Section 5, ratio form: "Write ω = (m, o), where o^(h) is taken to be an independent uniform value when the search of the attempt fails; A′_h reads only m."
3. **Conditional independence.** [Lean] "The R_n are independent given 𝒢" with "Pr[R_n | 𝒢] ≤ B for every 𝒢-history" is formalised as a kernel product: g is drawn, then the 256 coordinates x_n independently with laws ν_n(g), and R_n reads only (g, x_n). The hypothesis B < 1 in Corollary 4.3 is not needed.
4. **Finite spaces.** [argued] The oracles have infinite domains and H_off returns an unbounded stream; the Lean spaces are finite. That suffices because P_256 makes boundedly many queries and reads boundedly many words of each, but the document does not say so.
5. **Lemma 5.3′.** [Lean] The identity needs p > 0 and, on a finite space, does not need f ≥ 0; the ratio form does need f ≥ 0. Each use in Section 7 needs p > 0 on the good histories, i.e. a_4 − ε(E*_4) > 0 and p_5min > 0, which I did not check numerically.
6. **Lemma 1.1.** [Lean] "Identical until Coll" is formalised on one common space: two events that agree off Bad differ in probability by at most Pr[Bad]. Theorem 8.1 uses only one side of the two-sided bound.

## What is checked
All in `Chain.lean` (708 lines, sha256 0503e53cc45f100c0df448063e03ca4ec56c702615f034e967efbe6b1e2aab0c). All 29 printed theorems depend only on `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `axiom`, no `native_decide`.

| Document statement | Lean theorem | Status |
|---|---|---|
| V2 Cor 4.3 product bound, Pr[⋂ R_n] ≤ B^N | `Pr_all_chains_fail_le` | [Lean] full |
| V2 Lemma 4.1 + Cor 4.3, Pr[abort] ≤ Pr[Pow] + Pr[Pre] + B^N | `transfer` | [Lean] full; the inclusion of Lemma 4.1 is a hypothesis |
| Theorem 8.1 assembly, ε = B^256 + ε_pow + M_0·2^-161 + ε_samp + ε_coll | `epsilon_bound`, `epsilon_bound_256` | [Lean] full; Lemma 1.1 and the bounds on Pow and Pre are hypotheses |
| Union bounds (Lemma 4.4 rows sum to B; 6,419,200 searches; M_0 messages) | `Pr_exists_le`, `Pr_le_sum_of_cover`, `Pr_le_card_mul_of_cover` | [Lean] full; the covering is a hypothesis |
| Lemma 1.1 step, identical until bad | `abs_Pr_sub_le_bad` | [Lean] full |
| V2 Lemma 5.3 / Lemma 5.3′ identity | `E_sel`, `first_admitted`; `sel_of_first` and `sel_of_none` tie `sel` to the first admitted index | [Lean] full |
| Pr[no admitted] = (1 − p)^K ≤ e^{−Kp} | `Pr_exhaust`, `Pr_exhaust_le_exp` | [Lean] full |
| Ratio form, first inequality | `first_admitted_ratio` | [Lean] full |
| Ratio form, second inequality | `first_admitted_ratio_bound`, `cond_le_of_forall_masks` | [Lean] partly: under finding 2 |
| Odd L5 term without the ratio | `first_admitted_no_ratio` | [Lean] full |
| Exhaustion rows T_4ex, T_5ex, T_Tex | `exhaustion_row` | [Lean] full, given p ≥ pmin on good histories |
| Entry rows via ratio (7.4 energy, 7.6) | `entry_row` | [Lean] full, given the per-history hypotheses |
| Range-state part of T_5in, (r̄·even + odd)/θ | `entry_row_no_ratio`, `range_state_row`, `markov` | [Lean] full |
| Cantelli: E X = 0, E X² ≤ V, t > 0 ⇒ Pr[X > t] ≤ V/(V + t²) | `cantelli` (E X ≤ 0, event X ≥ t), `cantelli_strict` | [Lean] full; matches the document's form |
| Rows of Section 7 sum to 0.451487605665 | `rows_sum` | [Lean] exact |
| B^256 ≤ 2^-293; smallest N with B^N ≤ 2^-128 is 112 | `B_pow_256_le`, `B_pow_112` | [Lean] exact; the fractional exponent 293.694 is not checked |

The single attempt at L1 to L3 needs no probability lemma beyond the covering: ρ_0, ρ_1, ρ_2 and π_3 enter as row bounds.

Could not state: nothing in the slice. Bernstein is outside it and was left unformalised.

## Not checked
- Bernstein's inequality (finding 1).
- That the oracle model has the product shape the theorems assume: V2 Lemma 4.2, hypotheses (i) to (iii) of Lemma 5.3′, and freshness. These are hypotheses in Lean.
- The deterministic inclusions (V2 Lemmas 4.1 and 4.4) and Theorem 3.10.
- Every numeric row bound, the moment hypotheses fed to Cantelli (E X = 0, E X² ≤ V_X, V_t), and ε_pow, ε_samp, ε_coll as numbers.

## Commands
From `research/akita-completeness/`:

```
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/swarm/s15-lean-probability/Chain.lean > offset/swarm/s15-lean-probability/check.log 2>&1
```

Exit 0. `grep -c -E "sorry|axiom |native_decide" Chain.lean` prints 0. `git status --short` shows only `?? offset/swarm/`; nothing committed, no existing file edited.

Files are in /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s15-lean-probability:
- Chain.lean
- check.log
