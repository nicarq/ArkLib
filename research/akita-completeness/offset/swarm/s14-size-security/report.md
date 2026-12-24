Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES (wording only; the size and security numbers hold)

`report.md` was NOT written: the Write tool refused a report file for a subagent, and I did not work around it. This message is the full report. Scripts, logs and run outputs are in `offset/swarm/s14-size-security/` (`size_security.py`, `size_security.log`, `runs/`).

Base commit efbd142fd. Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719.

## Issues I can prove

1. **"73,231 bytes, the published figure/count" is not a figure of the paper.** [read] `refs/akita.txt` never prints 73,231. Its Tables 5 and 16 list 61.0 KB for 2^35 bits over p32, direct (lines 7215, 11044). Its Table 2 schedule (lines 997-1012) has block counts 110, 54, 14, 11, 9, 5; the analysed row has 110, 30, 12, 8, 7, 5. 73,231 is the planner figure of the catalog row at 999b59f0. The older archive already says so (`refs.md:14`). completeness-final.md lines 27 and 619 and soundness-final.md line 25 should say "catalog figure".
2. **73,231 is a maximum, not an expectation; "F′ adds 0 bytes" is exact only for the maximum and the fixed sections.** [exact] The real size is random, with mean about 70,750 bytes with or without the edit. The edit moves the mean Rice payload by under 7 bytes in my model. Nothing sent grows.
3. **No earlier check compared the patched planner with an unpatched build.** [run] "Neutral at factor 1.0" rested on the patched planner reproducing the artifact rows. It is now confirmed against a true pristine build (section 4). Pitfall for other workers: a cargo target directory shared between a patched and a pristine worktree silently links the patched libraries. My first "pristine" binary contained the `W2_` strings; I discarded it and rebuilt with a separate target directory.
4. **completeness-final.md Lemma 1.2 step 2 can drop its caveat.** [run] The fixed sections of a real 30-variable proof are exactly the modelled 49,556 bytes, and an honest proof is at most 73,231 bytes, not only 75,163.
5. Base problem, one line: the paper's Appendix G states a 128-bit per-instance floor (line 9163), while the code's tables enforce 169.07 = 0.265·638 (`sis/l2_table.rs:86`). The "169.070" of 32 instances is that floor, a certified lower bound, not a computed minimum.

## 1. The three numbers

All three are fixed sections + terminal Rice payload + nonce bytes (akita-schedules `src/runtime.rs:581-700`) [read].

| | Fixed | Rice payload of z_T | Nonces | Total | Kind |
|---|---:|---:|---:|---:|---|
| `proof_bound_bytes` | 49,556 | 24,576 | 1,031 | 75,163 | parser bound (wire budget of the payload) |
| planner estimate | 49,556 | 22,644 | 1,031 | 73,231 | maximum over proofs that pass the terminal cap |
| real 30-variable proof | 49,556 | 20,703 | 517 | 70,776 | one sample |

- **Fixed, 49,556** [run, exact]. Planner stage bytes: root 3,456; recursive 3,744 + 4,176 + 5,712 + 7,584 + 5,824; terminal 41,704, of which 22,644 is payload. Real run: ProofAtoms 70,255 − 20,703 + ProofLength 4 = 49,556.
- **Rice payload.** Per coordinate 9 + ⌊u/256⌋ bits, u = zigzag(z) ≤ 2|z| [read].
  - 24,576 = 16,384·12/8 is the scheduled wire budget (`tail_segments.rs:245-249`).
  - 22,644 = ⌊(147,456 + ⌊2·⌊√(16,384·cap_T)⌋/256⌋ + 7)/8⌋ with cap_T = 1,135,350,370 (`tail_golomb_rice_low_bits.rs:40-54`) [exact]. This is the paper's Cauchy–Schwarz bound (lines 10753-10757). It holds for every z_T with ‖z_T‖² ≤ cap_T, so no accepted proof has a larger payload. The code calls it an estimate; it is a bound.
  - 20,703 is the run's payload.
- **Nonces.** 505 proof-of-work counters and 7 fold nonces, LEB128. 1,031 = 498·2 + 7·3 + 7·2 is the sum of maximal widths [exact from the run's site list]. 517 in the run, by subtraction. Expected 510.5 + 7 = 517.5 [exact for the proof-of-work part].
- 75,163 − 73,231 = 1,932 = 24,576 − 22,644. 73,231 − 70,776 = 2,455 = 1,941 payload + 514 nonce.
- The paper's headline is none of the three (issue 1). The documents' headline, 73,231, is the middle row.

## 2. F′ adds zero bytes, section by section

| Section | Edit | Encoded object changes? |
|---|---|---|
| Commitments, compression images, openings | offsets on decomposed Z_q values | No. Offsets are recomputed, never sent (R2); field elements of fixed width [read] |
| Sum-check messages, final claims | (125′), (90′) subtract a public multilinear | No. Same count and degree; ẑ_a sent unshifted (R7) [read, specification only] |
| Norm sub-claims at L4, L5 | range 4,096·32² → 4,096·63² | No. Sent as field elements (`physical_l2_norm.rs:179-200`) [read] |
| E_resp at L5 | cap ×1.1 | No. Both caps are 31-bit [exact]. The only cap in the byte formula is the terminal's (`runtime.rs:647`) [read] |
| L5 A matrix | cap ×1.1 | No. Radius stays in the 2^44 bucket, rank 8 [run, exact] |
| Fold nonces | P_256 restart, 4,096 tries | Bound unchanged: n ≤ 255 and k ≤ 4,095 fit the 12-bit nonce, already in 1,031 |
| Proof-of-work counters | none | No |
| Terminal z_T (Rice) | none: T has no offset (R1) | Same cap_T, low bits 8, budget [run: the C1 plan differs from the published row only in the L5 cap] |
| Side digest, offsets, v9 tags | new | Never sent. A real proof is exactly fixed + payload + nonces, no header [run] |

- The Rice-coded values are not shifted limbs. Only z_T is Rice-coded and it carries no offset. The shifted y = z + o at L2 to L5 are committed as digits, never sent [read, run].
- What moves is the law of z_T, because S_T holds digits of offset values. From the exact digit laws in `budget.py` and the layout of L1, L4, L5, L10 (even positions: 2 low-digit rings + field digits 0, 2, 4; odd: 2 top-digit rings + field digits 1, 3, 5):

| Case | E(S_T) | Mean payload |
|---|---:|---:|
| unedited, measured S_5 | 34,494,309 (measured 34,489,200) | 20,670.2 |
| F′, same ‖z_5‖², top digit at the Lean bound +1/4 | 34,503,866 | 20,670.7 |
| F′, ‖z_5‖² at the published L5 cap | 34,538,683 | 20,672.8 |
| F′, ‖z_5‖² at the C1 L5 cap | 34,600,945 | 20,676.5 |

- Variances are [exact]; the normal step is [argued]. The one real payload is 33 bytes above the model mean, inside one sample's scatter.
- **Expected size under F′ at C1: about 70,745 to 70,751 bytes** (49,556 + 517.5 + 20,671 to 20,677).
- **Worst case under F′ at C1: 73,231 bytes** for every accepted proof. Parser bound 75,163. Both equal the unedited values [exact].

## 3. Module-SIS at C1

| Instance | Radius under F′ | Changed? | Bits |
|---|---|---|---|
| L0 root A | ℓ∞ 4·51·262,143 = 53,477,172 | no | 169.070 (floor) |
| L1, L2 A | ℓ∞ 4·31·4,095 = 507,780 | no | 169.070 (floor) |
| L3 A | ℓ∞ 4·31·1,023 = 126,852 | no | 169.070 (floor) |
| B, D, compression | ℓ∞ 7, 15, 31, 63; 1 | no | 169.070 (floor) |
| L4 A (rank 7, width 256) | ℓ2² 64·13²·776,026,197 = 2^42.932 | no | key 2^43: 173.840 |
| L5 A (rank 8, width 128) | ℓ2² 64·13²·1,603,011,704 = 17,338,174,590,464 = 2^43.979 | cap ×1.1, was 2^43.842 | key 2^44: 195.835 |
| T A (rank 8, width 128) | ℓ2² 64·13²·1,135,350,370 = 2^43.481 | no | key 2^44: 195.835 |

- **L5 inside its key**: 17,338,174,590,464 ≤ 2^44, room 1.444%; largest cap in the bucket 1,626,496,490 [exact]. The estimator is called at the bucket, so the L5 tuple is identical before and after [read `l2_table.rs:65-84`; run].
- **Independent Euclidean estimate** [exact, my own implementation of the paper's method with cost 0.265·β]: at the keys β = 656, 739, 739, giving 173.840, 195.835, 195.835, equal to the code. At the exact C1 radii: 174.635, 196.100, 202.195.
- **Code estimator, unpatched build** [run]: `published` gives minimum 169.070 and the three ℓ2 figures; `fixed` gives L5 ×1.1 → exact 2^43.979, table 2^44, minimum rank 8, 195.835.
- **Offsets enlarge no extracted norm** [read, exact]. Every A instance reads a difference of two sibling responses. Siblings share o^(h), keyed at F_h before the fold challenge, so it cancels. Digits stay in the published alphabets. A cross-attempt collision combines two such differences, each with its own shared offset. The keying is what carries this: with offsets differing between siblings the radii would be 539,400 (L2) and 130,696 (L3), and a single un-subtracted L5 response would give 2^44.260, above the key. No instance reads either.
- **Minimum 169.070 unchanged: confirmed**, with the caveat of issue 5.

## 4. The probe patch

- Read in full (7 files). It equals `git diff HEAD` of `/tmp/akita-w2/akita` byte for byte [run].
- With every `W2_*` variable unset, every added branch is behind `W2_K10`, `W2_K9`, `W2_DETONLY`, `W2_PACKED` or `W2_GALOIS`. The cap multiplier defaults to 1.0 and is skipped at 1.0. `CommittedSourceEncoding::for_producer` is a pure match. The thread-locals are read only under a flag [read].
- By run on the 30-variable fp32_dense row, pristine against patched, flags unset:
  - `published`: identical.
  - `plan canonical` (full search): identical except the timing line.
  - `fixed`: identical.
  - pristine plan rows against the artifact rows: identical.
  - patched `W2_CAPMUL_5=1.1` against the archived C1 TSV: identical except timing.
  - patched factor 1 against C1: one line differs, L5 cap 1,457,283,367 → 1,603,011,704.
- **Neutral with flags off: confirmed.**

## Proposed text changes

- completeness-final.md line 27: replace "the published count" by "the figure of the catalog row. It is the largest size of a proof that passes the terminal cap: fixed sections 49,556, Rice payload at most 22,644, nonces at most 1,031. A real unedited 30-variable proof is 70,776 bytes. The paper's tables list a different schedule." After "F′ adds 0 proof bytes ... (R2)" add "No section changes length and the maximum is unchanged; the mean Rice payload moves by under 7 bytes in the model of swarm/s14-size-security."
- completeness-final.md lines 140 and 608: "The honest proof has at most 73,231 bytes, and any parsed proof at most 75,163. The fixed sections of a real 30-variable proof are exactly the modelled 49,556 bytes [run]."
- completeness-final.md line 105 and soundness-final.md line 43: add "A build of the unpatched revision gives identical published, plan and fixed outputs [run]."
- soundness-final.md line 25: "planner estimate" → "planner figure of the catalog row, a maximum". Section 9: add "169.070 is the table floor 0.265·638, a lower bound."

## Not checked

- The LGSA infinity-norm estimator was not reimplemented; ℓ∞ bits come from the code's estimator only.
- The mean payload uses a normal approximation and ignores conditioning on terminal admission; one real sample supports it.
- F′ is not implemented, so no F′ proof was measured; the section table is a reading of the specification.
- Proof-of-work targets and nonce widths come from one run's event list, not from the plan builder's source.
- Sum-check degrees and message counts under (125′) and (90′) were not counted in code.

## Commands and exit codes

Worktrees: `/tmp/akita-swarm/s14-size-security/pristine` (HEAD + the two example files; `k5_events.rs` has one changed line that prints every event) and `.../patched` (HEAD + `git apply pricing/planner-probe.patch` + `w2_probe.rs`).

| Command | Exit |
|---|---:|
| `git -C /tmp/akita-w2/akita diff HEAD` diffed against `pricing/planner-probe.patch` | 0 (equal) |
| `git worktree add` ×2, `git apply` | 0 |
| `runs/build.sh` (patched probe; `k5_events` with `--features logging-transcript`; `-j 4`, release) | 0, 0, 0 |
| `CARGO_TARGET_DIR=.../target-pristine cargo build --release -j 4 -p akita-planner --example w2_probe --features catalog-security` in `pristine` | 0 |
| `strings` count of `W2_`: pristine 0, patched 7 | |
| `runs/run_planner.sh` (8 probe runs) | 0 each |
| the six diffs of section 4 | 0, except factor 1 against C1 (one line) |
| `RUST_MIN_STACK=268435456 K5_NUM_VARS=30 K5_VERBOSE=100000 bin/k5_events` in `pristine` | 0, `verified=true`, 70,776 bytes |
| `python3 -B size_security.py > size_security.log` | 0 |

`build.sh` as archived builds the pristine probe into the shared target directory; that binary was discarded and replaced by the fourth command.

## Files

- `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s14-size-security/size_security.py` and `size_security.log`
- `.../swarm/s14-size-security/runs/` (`published_*.tsv`, `plan_*.tsv`, `fixed_*.tsv`, `k5_full_nv30.log`, `build.sh`, `run_planner.sh`, `build.log`)
- Binaries and worktrees: `/tmp/akita-swarm/s14-size-security/`
