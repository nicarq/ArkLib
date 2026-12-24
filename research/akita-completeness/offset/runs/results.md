# Honest prover on structured roots, fp32 direct, 30 variables

23 December 2026. Real prover, revision 999b59f0 plus the measurement-only `instrument.patch`. Full schedule: 2^30 variables, planner estimate 73,231 bytes, native proofs 68,504 bytes (zero table) to 70,799 bytes. Probing all 4,096 nonces at L3 to T, a proof takes 18 s and 4.6 GB, so no reduced schedule was needed. Compute: 21 minutes. Labels: **measured** (with n), **argued**, **guess**.

## Answer

**No input failed.** On 59 distinct admitted transcripts every proof verified; no stage used more than 2 nonces. The lowest per-attempt admission rate was 0.9207, 37 times the premise's 1/40 (measured, n = 4,096, 95% lower bound 0.912). It came at L3 on `dig64` (L0 digits in {0, −64}). L4 and T admitted all 241,664 attempts and L5 rejected 22. All rejections were range failures; no energy cap rejected any of 966,656 attempts (measured).

**Closest approach**, largest successor energy of an admitted attempt (measured, none over threshold):

| Successor | Largest | Threshold | Room | Input |
|---|---:|---:|---:|---|
| S_4 | 23,739,343 | 25,033,103 | 5.2% | `dense_pt_zero` |
| S_5 | 45,114,100 | 47,009,140 | 4.0% | `dig64_pt_zero` |
| S_T | 34,991,953 | 36,624,205 | 4.5% | `ext` |

Per-transcript means on nonzero inputs: 22.85M to 23.57M (S_4), 44.06M to 44.72M (S_5) and 34.24M to 34.74M (S_T); dense means 23.5M, 44.4M, 34.5M.

## Low digits

On nonzero inputs the L3, L4 and L5 low digits are uniform within noise (measured, 6.7·10^7 to 2.5·10^8 admitted coefficients per level per run). The share in {0, −b/2} is 0.0625 ± 0.0001 at b = 32 and 0.0312 to 0.0313 at b = 64. Total variation from uniform is at most 0.00018, 0.00037, 0.00045, as on dense controls. Only the zero table gives b/2-structured stage inputs: all zero, every attempt admitted.

## Why the structure dies

Dumps of 7 runs show no nonzero cell from S_3 onward whose digits all lie in {0, −b/2} (measured, `dumpcheck.tsv`). From S_2 onward each stage input holds commitment images of the previous rows. These are uniform mod q for any nonzero row, and every response position mixes them (argued).

## Checks

- The successor energy of an attempt is E(kept) − P(kept) + P(attempt), P the packed response-plane energy under the prover's own packing. Three verified proofs keeping a later admitted nonce at L3, L4 or L5 match exactly (`valcheck.txt`).
- Unpacked plane energy equals the prover's `z_l2_sq` on every run.
- The dense control reproduces the archive: S_3 energy 22,703,581, L3 rate 0.934 (c2x-break: 0.932).

## Limits

- Hand-chosen roots, one setup. Repeated transcripts (`digset_m64_0` = `dig64`, point-zero seeds) count once.
- A rate below 10^-3 on some other root is not excluded. Guess: unlikely, by the image argument.

## Commands

```sh
sh batch.sh inputs.tsv; sh batch.sh seeds.tsv
DUMP=1 BAD_PROBES=1,1,1,1,1,1,1 sh batch.sh dumps.tsv
python3 analyze.py $(ls -d runs/*/ | grep -vE 'probe|val_|dump_') >results.tsv
python3 summary.py results.tsv
python3 valcheck.py runs; python3 dumpcheck.py runs/dump_*/dump
```
