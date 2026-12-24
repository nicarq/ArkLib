Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES (minor; no premise falsified)

All seventeen premises hold in every part the unedited prover makes observable: 19 real 30-variable fp32 dense transcripts, 1,961 checks, 0 failures. ρ_0 and ρ_1 recomputed from the measured layout match the cited values to all ten digits.

`report.md` was NOT written: the harness refused the Write call for a report file, so the full report is in this message. Everything else is in `offset/swarm/s11-layout-premises/` (patch, scripts, logs, small dumps).

## Issues I can prove (none changes a bound)

1. **L11 overstates the bit range at L4, L5, T.** [run] Mask c reads bits [cK, (c+1)K) only at L0 to L3. At L4, L5, T mask c is the c-th accepted candidate: L4 used candidates [0,1,7,8,9,10,13,14] of 172, L5 [0,1,3,4,5,6,7] of 165, T [1,2,4,7,9] of 151, K = 130. The ranges stay disjoint and (A2) already charges a pool that runs out.
2. **L12's ϑ is never drawn at this configuration.** [run] No EvaluationBatch (family 100) or ExtOpeningClaimBatch (102) record occurs in the 2,066 transcript events; with one claim per level the weight is the constant one (paper line 2656). The record before each fold nonce is the opening payload, with nothing squeezed in between.
3. **L14 names a z_linf_cap the schedule does not set.** [run] Prover and verifier both hold `z_linf_cap = None` at T; only i16, canonical form and the 24,576-byte budget act in the decoder.
4. **The measured schedule is the published one, not C1.** [run] The unpatched revision loads L5 cap 1,457,283,367 (C1: 1,603,011,704). L4 cap 776,026,197 and T cap 1,135,350,370 equal C1's. The cap is read only at admission [read], but no C1 run was made.

## Not checked

- A run at C1 itself.
- Any F′ code (the measured prover is the unedited protocol).
- The ϑ order for instances with more than one claim [read only: `fold_kernels.rs:95-99`].
- The Rice cost formula, the cited mask laws, and model M.
- A natural retry: none occurred in 18 runs, so retry evidence comes from an env-gated hook that discards attempts the prover had admitted.
- Multi-group or multi-polynomial instances.
- The field values behind the E digits at L0 and L1 (their digit streams and positions were checked, their decomposition was not).

## Record

- Base commit efbd142fd; Akita 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719; worktree `/tmp/akita-swarm/s11-layout-premises`.
- `instrument.patch`: 11 files, +827, dump code behind `S11_DUMP`, retry hook behind `S11_FORCE_REJECT`, new example `s11_layout`.
- Inputs: `random` (uniform in [0,q), seed 1); `structured` (nonzero only on the first 16 coefficients of each ring element, every base-128 digit 0 or −64); random seeds 2 to 17; `retry` (seed 1, hook discards nonce 0 at L1, nonces 0 and 1 at L3, nonce 0 at L5).
- All 19 proofs verified (70,716 to 70,776 bytes); prover and verifier event streams are identical.
- Big dumps: `/tmp/akita-swarm/s11-dumps/<run>/` (about 200 MB each; sha256 in `dumps/<run>/sha256.txt`).

## Results by premise

Numbers are from `random` unless marked; `structured`, `retry` and the 16 seeds agree. "F′" says whether offsets or the C1 cap could change the fact.

| # | Falsified if | Measured | Verdict | F′ |
|---|---|---|---|---|
| L1 fold kernel, (R,P) at L2..T | a response coefficient differs from Σ_r c_r·S[rP+p] over the dumped packed cells | 0 mismatches of 131,072 / 65,536 / 32,768 / 16,384 / 16,384. Controls fail: unpacked cells mismatch 130,830 / 65,329 / 32,676 / 16,356 / 16,365; reversed rows mismatch nearly all. (R,P) = (30,1024), (12,512), (8,256), (7,128), (5,128) | HOLDS [run] | No: F′ changes cell values, not which cells are read |
| L2 packing map | no single fixed matrix, or its rows differ from the stated pattern | One integer 128×128 matrix (least-squares fit) reproduces every cell on 30,536 / 5,904 / 1,972 / 896 / 634 cells, same at every level. 32 single rows (+1) at committed [0,16) ∪ [64,80), reading logical j ≡ 0 mod 4; 48 rows a+b at [16,64) with partner b−a at gap 96, 64, 32; PPᵀ and PᵀP diagonal; w = 1 on 32 coordinates, 2 on 96 | HOLDS [run] | No |
| L3 A_j = 392 | any of 128 shifts differs | {392}, both orientations, from the fitted matrix | HOLDS [exact] | No |
| L4 response planes | witness z range differs from digits of dumped z | 0 mismatches of 31,457,280 / 1,572,864 / 393,216 / 131,072 / 65,536 / 32,768 digits (S_1..S_T), final carry 0. Digit-major control mismatches 84% to 96% | HOLDS [run] | Layout no; content yes by design (digits of y = z + o at L2..L5) |
| L5 field planes | witness e, t ranges differ from the digit streams, or a stream differs from digits of dumped field values | Ranges equal the streams at every level. Own decomposition: 0 mismatches on 307,200 + 30,720 (S_3), 86,016 + 10,752 (S_4), 43,008 + 6,144 (S_5), 43,008 + 5,376 (S_T) | HOLDS [run] | Layout no; values yes |
| L6 window | a recomposed value is x above T or x − q below it | "recomposed = x iff x ≤ T" for every value. Base 16 uses T_δ = 2,004,318,071: 1,302 + 136 samples lie in (T_δ, q/2] and a q/2 threshold misclassifies exactly those. Bases 32 and 64 use q/2 = 2,147,483,598 | HOLDS [run] | Holds for whatever F′ feeds this routine; whether F′ uses it is for s01/s02 |
| L7 S_3 layout | boundaries or literal index formulas fail | response [0,3072), field [3072,5712), binary [5712,5904), live 5,904 of 6,144 cells. Formulas (2r+e) mod 3 and e mod 8: 0 mismatches (2,640 field cells). Binary values {−1: 12,267, 0: 12,309}. 30 + 300 field elements × 8 | HOLDS [run] | No |
| L8 S_4 layout | same | [0,1024), [1024,1780), [1780,1972), 1,972 of 2,048 cells; 12 + 96 = 108 elements × 7 | HOLDS [run] | No |
| L9 S_5 layout | same | [0,512), [512,896); even/odd response formula and field digit parity: 0 mismatches | HOLDS [run] | No |
| L10 S_T layout | same | [0,256), [256,634), zeros to 640 | HOLDS [run] | No |
| L11 masks | wrong weight or value, or own decode of the dumped message does not give the masks | Weights exactly (31 ±1, 10 ±2) at L0 and 31 ±1 elsewhere. Own decoder (colex unrank, low w bits = signs) reproduces every mask. K = 128 (41 sign, 87 rank bits) at L0; 129 (31, 98) at L1..L3; 130 (31, 99) at L4..T. Over all runs, used masks have operator norm ≤ 12.9992, skipped in-range candidates ≥ 13.0163 | HOLDS [run] except issue 1. Independence under M and the cited laws: NOT OBSERVABLE | No |
| L12 order | an absorb between nonce and challenge message, or a record between v_pub and nonce | Per level: ExtOpeningReduction atoms (levels 2 to 6 only), FoldBinding, OpeningPayload, FoldResponseNonce, FoldChallengeWork nonce and check, one FoldChallenge squeeze of exactly the decoded length (16,384 / 1,776 / 488 / 200 / 2,800 / 2,688 / 2,456 bytes), NextWitness. Retry run: 7 nonce records for 11 probed attempts; each attempt has its own message | HOLDS [run] for records that exist. ϑ: NOT OBSERVABLE (issue 2). E_h, T_h, F_h keys: NOT OBSERVABLE (F′ objects) | Possibly: holds only if the F′ implementation adds no absorb (s01/s02) |
| L13 compositions | layout range lengths differ | S_3 393,216 / 337,920 / 24,576; S_4 131,072 / 96,768 / 24,576; S_5 65,536 / 49,152 / 0; S_T 32,768 / 48,384 / 0. Quotient rows: 15 in S_1, 11 in S_2, 0 after | HOLDS [run]. "No un-offset digits": NOT OBSERVABLE | Counts no |
| L14 terminal | the real decoder accepts an altered payload, or prover and verifier bounds differ | Real payload 20,691 bytes decodes to the prover's z_T. Refused: trailing zero byte, one byte short, budget one byte too small, nonzero padding bit (`structured`, 4 padding bits), 540,672-byte payload. i16::MAX and MIN accepted; beyond i16 is not encodable at zigzag width 16. Verifier layout = prover layout (cap None, Rice 8, 24,576, 16,384 coordinates). Verifier ℓ2 norm of decoded values 1,074,542,196 = ‖z_T‖² of the dump; cap 1,135,350,370 both sides | HOLDS [run]. z_linf_cap branch: NOT OBSERVABLE (issue 3). Rice formula stays cited; real cost 10.10 bits per coordinate | No |
| L15 L0 carry | own fold of own table differs from prover z_0 | Recomputed in-process from the caller's table with no prover code: 0 mismatches of 5,242,880 at index (p·5+digit)·2048+k, in all 19 runs; digit-major index mismatches 5,238,595. Digit planes 0-3 in [−64,63], top plane in [−8,8]; 33,562,480 cells at −64. 1,024 masks, sampled in ring 64, stride 32, squared weight 71 | HOLDS [run] | No |
| L16 L1 carry | fold over unpacked S_1 differs from z_1, a cell leaves [−4,3], or a packed S_1 exists | 0 mismatches of 524,288. S_1: 57,546,368 digits, all in [−4,3]. No packed S_1 is built (packed variants exist for S_2..S_T). 110 masks, ring 128, stride 16, squared weight 31 | HOLDS [run] | Layout no. S_1 field cells get offsets but stay 3-bit digits, so the bound 4 is kept |
| L17 signs at L0, L1 | rejection on, a candidate skipped, or a sign is not the stated message bit | Rejection off, candidates = masks = 1,024 and 110, mask c at bits [cK,(c+1)K), all 19 runs | HOLDS [run] for the code facts. Fairness and independence are model M: NOT OBSERVABLE, not contradicted (below) | No |

## ρ_0, ρ_1 from the measured layout [exact]

ρ = coordinates · (exp(−(hi+1)²/2V) + exp(−(−lo+1)²/2V)), V = rows · squared weight · bound².

| | rows | sq. weight | cell bound (largest seen) | coordinates | interval read by the probe | V | recomputed | cited |
|---|---:|---:|---:|---:|---|---:|---|---|
| L0 | 1,024 | 71 | 64 (64) | 5,242,880 | [−149,796, 112,347] | 297,795,584 | 3.279282522560e-3 | 3.279282523e-3 |
| L1 | 110 | 31 | 4 (4) | 524,288 | [−2,184, 1,911] | 54,560 | 1.478524806338e-9 | 1.478524806e-9 |

Every input is a dumped quantity. Observed responses sit far inside: z_0 in [−51,701, 52,383], z_1 in [−616, 606].

## Sign statistics [run]

- Pooled over 18 transcripts: L0 377,619 plus of 755,712 (z = −0.55); L1 30,608 of 61,380 (z = −0.66). By level L0..T: −0.55, −0.66, −0.40, −1.76, +0.48, −1.76, +0.87.
- 126 per-transcript, per-level z-scores: mean square 1.159. The largest is −3.87 (seed 13, L5, 80 plus of 217). Those bits are the squeezed message bits (decode check holds); the chance the largest of 126 fair |z| exceeds 3.87 is 1.4%. L5 is outside L15 to L17.
- ‖z_1‖²/(31·E(S_1)) is 0.978 (`random`) and 1.100 (`structured`). Against 200 fair-sign redraws on the same cells and positions, mid-rank p = 0.216 and 0.978; over 18 transcripts the ranks are uniform (KS D = 0.159, p = 0.71).
- ‖z_0‖²/(71·E(S_0)) is 1.0009 and 0.9890.

## Proposed text changes to completeness-final.md Section 4

- **L11**, first sentence: "Within one attempt the R_h masks of a group are decoded from disjoint K-bit ranges of one squeezed message. At L0 to L3 mask c reads bits [cK, (c+1)K). At L4, L5 and T mask c is the c-th accepted candidate of a pool of 172, 165 and 151 candidates, K = 130, read in order. So the masks are independent under M, given that the pool does not run out (A2)."
- **L12**, after "ϑ": "(at C1 each level has one claim, the weight is the constant one and nothing is drawn)".
- **L14**, after "the z_linf_cap": "(not set at T in this schedule)".
- **L15**: optionally add "(the top digit lies in [−8, 8])".
- **L15, L16, L17 evidence column**: replace "no L0 dump was examined" / "no L1 dump was examined" with a reference to this measurement; add the same reference for L2 to L5, L7 to L10, L13.

## Commands (all exit 0)

```sh
git -C /tmp/akita-w2/akita worktree add /tmp/akita-swarm/s11-layout-premises HEAD
# apply instrument.patch, then in the worktree:
cargo build -j 4 --offline --release -p akita-pcs --example s11_layout --features logging-transcript
env S11_DUMP=/tmp/akita-swarm/s11-dumps/random S11_INPUT=random S11_SEED=1 RUST_MIN_STACK=268435456 \
  RAYON_NUM_THREADS=12 ./target/release/examples/s11_layout      # 25 s; also structured, seeds 2..17
env S11_DUMP=/tmp/akita-swarm/s11-dumps/retry S11_INPUT=random S11_SEED=1 S11_FORCE_REJECT=1:1,3:2,5:1 \
  RUST_MIN_STACK=268435456 RAYON_NUM_THREADS=12 ./target/release/examples/s11_layout
PY=/tmp/refv2b-venv/bin/python     # Python 3.15.2, numpy 2.5.5
$PY -I analyze.py /tmp/akita-swarm/s11-dumps/random > analyze.random.log   # 103 HOLDS; structured 103; retry 107
./run_seeds.sh N                   # seeds/analyze.seedN.log, 103 HOLDS each, N = 2..17
python3 -I signs_all.py /tmp/akita-swarm/s11-dumps/{random,structured,seed2..seed17} > signs_all.log
$PY -I signnull.py /tmp/akita-swarm/s11-dumps/<run> 200 > signnull/<run>.log
```

Instrumentation notes: opening rows for fold h are dumped under the previous level tag (`L{h−1}_e_field.u64`), which `analyze.py` accounts for; level 6 is T; `signnull.log` at the folder root is an earlier 24-redraw run superseded by `signnull/`.

## Files (all under /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s11-layout-premises/)

- instrument.patch
- analyze.py, analyze.random.log, analyze.structured.log, analyze.retry.log, seeds/analyze.seedN.log, run_seeds.sh
- events.random.condensed.txt, events.structured.condensed.txt, events.retry.condensed.txt
- signs_all.py, signs_all.log, signnull.py, signnull/ (per-run logs and ranks.txt)
- dumps/<run>/ (stdout.log, log_prover.tsv, log.tsv, events_prover.tsv, sha256.txt)
