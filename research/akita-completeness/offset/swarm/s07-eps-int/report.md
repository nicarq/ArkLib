# s07-eps-int: the soundness error term, term by term

Saved by the coordinator from the worker's hand-back, because the worker could not write this file. Base commit efbd142fd. Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719. Paper line numbers refer to `refs/akita.txt`. Script and logs are beside this file (`eps_int.py`, `plan_dump.txt`, `eps_int_published.log`, `eps_int_C1.log`).

Verdict: ISSUES, small. None overturns soundness-final.md. ε_int for the fp32 direct schedule is 2^-114.48, inside the cited interval, and the effective-bits table holds.

## Possible errors, first

1. **soundness-final.md P17 uses shell sizes where (188) asks for the sampled family. Size: 0.0108 bits.** [read + exact]
   - Line 455 gives "exact sizes 2^128.088 at L0, 2^129.621 at L1 to L3". Those are the whole sparse shells.
   - At 999b59f0 an unfiltered family is "exactly uniform on the first 2^K shell elements", K = floor(log2 |S|) (`crates/akita-challenges/src/sampler/stream.rs`, module doc about lines 17-19, and `SparseChallengeShell::new` lines 202-209). So |C^acc| is 2^128 at L0 and 2^129 at L1 to L3.
   - The code's own fold work target at L3 confirms it: 3 bits for W = 12 fits a 2^129 set; 2^129.621 would give 2 bits.
   - Effect: fold terms are 1120/2^128, not 1032.7/2^128, so ε_int is 2^-114.4793, not 2^-114.4900. The cited bracket still contains it.
2. **The (211) column and ϵ_max in Section 7 omit a factor the paper's own definition includes. Size: 12.000 bits, in the safe direction.** [read + exact]
   - Lemma 10.42 defines ε_st,t := 2^(−g_t)·N_t/|E| with the work-predicate target g_t (line 5983). Theorem 10.46 uses that as the address weight in (211) (line 6304).
   - With the code's targets, every non-fold weight is at most 2^-128.0003 and the largest weight is a fold coordinate, 1/2^128. The literal (211) then gives 86.0 / 64.0 / 48.0 bits at Q = 2^42 / 2^64 / 2^80.
   - Section 7.2 prints 73.81-74.00 / 51.81-52.00 / 35.81-36.00. That is a valid weaker bound.
   - The paper is inconsistent here: line 4201 says "no credit for proof-of-work", line 5983 builds the credit into ε_st,t, line 4393 says a stage "may" take it.
3. **Paper: Corollary 10.48 cites a "transition closure of Section 12.2" that does not exist.** [read] Line 6429 says the ceiling (215) is enforced by it. "closure" appears nowhere else in the paper, and Section 12.2 (line 6991 on) mentions neither (195) nor a Fiat-Shamir budget. Nothing in the paper or code enforces (195) for fp32.
4. **Without credit, ϵ_max is exactly 4095/|E| = 2^-116.0004, not a range.** [exact] The upper end 4668/|E| at line 662 is a cap that no stage attains.

## Result

Exact rationals; q = 2^32 − 99, |E| = q^4, log2|E| = 127.9999998670.

| Quantity | Computed | soundness-final.md |
|---|---|---|
| ε_int, filtered families at certified floor 2^128 (upper bound) | 11753.0010/2^128 = 2^-114.4793 | in [2^-114.548, 2^-114.307] |
| ε_int, filtered families at whole shell 2^129.621 (lower bound) | 11739.5014/2^128 = 2^-114.4809 | same |
| λ_eff (214) at Q_max 2^42 / 2^64 / 2^80 | 72.479 / 50.479 / 34.479 | 72.31-72.55 / 50.31-50.55 / 34.31-34.55 |
| (215) ceiling, c = 4096 | 74.000 / 52.000 / 36.000 | 116 − log2(Q_max+1) |
| per query −log2 ε_int | 114.479 to 114.481 | 114.31 to 114.55 |
| per query −log2 ϵ_max, no credit | 116.0004 | 115.81 to 116.00 |
| (211), no credit | 74.0004 / 52.0004 / 36.0004 | 73.81-74.00 / 51.81-52.00 / 35.81-36.00 |
| (211), with 2^(−g_t) | 86.000 / 64.000 / 48.000 | not tabulated |
| Q_max = 2^128 | (Q_max+1)·ε_int = 2^13.52 > 1 | vacuous |

- The only uncertainty left is |C^acc| at L4, L5 and T (certified ≥ 2^128, at most the shell). It moves ε_int by 0.0017 bits.
- The declared profile (50, 2^64) meets (195) with 0.479 bits to spare. [exact]

**(a) Cited figures.** The interval contains the exact value. The table's lower ends (72.3, 50.3, 34.3) are valid; the exact figures are 0.17 bits better.

**(b) F′ at C1: the edit changes no term.**
- The same script on `fixes-final/planner-rerun/C1_plan.tsv` gives output identical except the title line. [run]
- The C1 rows differ from the published rows in one field, the L5 cap. No term of (183), (188)-(194) reads a cap. [exact]
- The norm shape (LimbGram, block 4096, hence N_pair and N^norm) is derived from the modulus, response length, fold basis and digit count only (`akita-params/src/sis/physical_l2.rs`, `derive`, lines 194-247). [read]
- This rests on the edited specification as written (R5 to R9). F′ and P_256 are not implemented, so no challenge ledger exists for the edited verifier. [read]

**(c) Dominant term and the paper's profile.**
- k_ring at L0 and L1 (2·2048 each, QuotientLift) is 8192/|E| = 69.70% of ε_int. All six k_ring terms are 74.06%. Next are the range-tree rounds at 9.26% and the L0 fold term at 8.71%.
- The paper states no concrete (λ_FS, Q_max) for fp32: every occurrence is symbolic. [read]
- Its only concrete transcript figures are the per-site target 2^-128 of (146) and "128-bit classical-ROM transcript target" in Table 14 (line 10867).
- Read as λ_FS under (195), 128 is unattainable: λ_eff ≤ 114.48 at Q_max = 0 and 50.48 at 2^64. Read per query with work predicates, 2^-128 holds. Nothing conflicts with (50, 2^64), but the paper never says which reading Table 14 means.

## Term table

Field-challenge numerators over |E| (sum 10,633 = 2^-114.6237):

| Term of (189) | L0 | L1 | L2 | L3 | L4 | L5 |
|---|---:|---:|---:|---:|---:|---:|
| k_ring (186) | 4096 | 4096 | 128 | 128 | 128 | 128 |
| ⌈log n_h⌉ | 4 | 4 | 5 | 5 | 4 | 4 |
| µ′_h | 26 | 22 | 20 | 18 | 17 | 17 |
| β_h µ′_h | 26 | 22 | 20 | 18 | 0 | 0 |
| Σ µ′(d_s+1) (b⋆; d) | 130 (8; 4) | 176 (16; 2,4) | 160 (16; 2,4) | 180 (32; 4,4) | 221 (64; 2,4,4) | 221 (64; 2,4,4) |
| Σ (m_s − 1) | 0 | 1 | 1 | 3 | 8 | 8 |
| 1 + β_h | 2 | 2 | 2 | 2 | 1 | 1 |
| N^norm = N_pair + δ_f | 0 | 0 | 0 | 0 | 24+2 | 12+2 |
| 3µ′_h | 78 | 66 | 60 | 54 | 51 | 51 |
| (190) Stage 3, o_h = 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| level subtotal | 4362 | 4389 | 396 | 408 | 456 | 444 |
| (191) ε_tensor = κ + 2m_max, κ = 2 | – | – | 42 | 38 | 34 | 32 |

- Terminal: ε_tensor,T = 32 (m_max 15). (192) ε_grp = 0. (193) ε_batch = 0.
- Fold terms (188), (183), as W/|C^acc|: L0 1024/2^128; L1 110/2^129; L2 30/2^129; L3 12/2^129; L4 ≤ 8/2^128; L5 ≤ 7/2^128; T ≤ 5/2^128.

## How the parameters were obtained

- Schedule rows from `published.tsv` and `C1_plan.tsv` (earlier planner runs, read).
- Every challenge with its bad-set numerator from running `k5_plan_dump` in `/tmp/akita-w2/akita`: 519 runs. [run]
- The script derives each (189) parameter from the schedule row and checks it against that ledger: 64 of 64 checks pass. ⌈log n_h⌉ is taken from the ledger alone.
- Range-tree shapes: the paper's table near line 2948; N_pair is (89); ε_tensor is Definition 10.27 with (282). [read]
- Code against paper [run]: the code prices α at 2d − 1 on every level, so 255 at L2 to L5 where the paper gives k_ring − 1 = 127. It has no site for β_h µ′_h, which agrees with Lemma 10.42 (line 6009). Other numerators are equal.

## Proposed text changes to soundness-final.md

- Lines 7, 253, 451, 660: "ε_int(sch) = 2^−114.48 (between 2^−114.4809 and 2^−114.4793; the ends differ only in |C^acc| at L4, L5 and T)".
- Line 455: "|C^acc|: the sampled families, 2^128 at L0 and 2^129 at L1 to L3 (the first 2^K elements of shells of size 2^128.088 and 2^129.621); certified ≥ 2^128 at L4, L5 and T".
- Line 458: replace the caps row by "⌈log n_h⌉ = 4, 4, 5, 5, 4, 4; β = 1 at L0 to L3, 0 at L4 and L5; ε_tensor numerators 42, 38, 34, 32, 32; ε_grp = 0".
- Line 662: "ϵ_max = 4095/|E| without work-predicate credit. With the 2^(−g_t) factor of Lemma 10.42 (line 5983), ϵ_max = 2^−128 and (211) gives 128 − log2 Q bits".
- Section 7.2 table: λ_eff 72.48 / 50.48 / 34.48; (211) 74.00 / 52.00 / 36.00, and 86.0 / 64.0 / 48.0 with credit.
- Note for the author: the dangling "transition closure of Section 12.2" (line 6429), and that Table 14's "128-bit transcript target" is a per-query figure that (195) cannot express.

## Not checked

- |C^acc| exactly at L4, L5 and T.
- That `relation=ReducedEvaluation` is the QuotientFree route and that d_max = d_a on every level (from a code comment, `transcript_grinding.rs` lines 953-959). [read]
- ⌈log n_h⌉ independently of the code.
- The edited verifier's challenge list by execution.
- The paper's setup-offload fp32 schedule of Table 2.
- Seen in passing, not assessed [read]: the code draws a fold group's challenges from one squeezed message and grinds the fold challenge (10 bits at L0). The paper describes per-coordinate rejection streams (Lemma 10.2) and gives fold terms no work credit (about line 4388).

## Commands

```
cd /tmp/akita-w2/akita && ./target/release/examples/k5_plan_dump > plan_dump.txt        # exit 0
python3 -I eps_int.py .../fixes-final/planner-rerun/published.tsv plan_dump.txt "published 999b59f0" > eps_int_published.log   # exit 0
python3 -I eps_int.py .../fixes-final/planner-rerun/C1_plan.tsv plan_dump.txt "F' at C1 ..." > eps_int_C1.log                  # exit 0
diff eps_int_published.log eps_int_C1.log                                               # exit 1, title line only
```

sha256 prefixes: published.tsv 955f31d2aa1379a5, C1_plan.tsv 4bb91deb53a14642, plan_dump.txt 6d9750c2489e46c5, fp32_dense.aks aacc57cdf587d2b8.
