"""Compact per-input table and the closest approach to failure, from results.tsv.

usage: python3 summary.py results.tsv
"""
import csv
import sys

THRESH = {"L3": 25_033_103, "L4": 47_009_140, "L5": 36_624_205}
rows, seen = [], set()
for r in csv.DictReader(open(sys.argv[1]), delimiter="\t"):
    if r["name"].startswith(("val_", "dump_")) or r["transcript"] in seen:
        continue  # a repeated transcript (same root, same point) is one sample, not two
    seen.add(r["transcript"])
    rows.append(r)
f = lambda r, k: float(r[k]) if r.get(k) not in (None, "") else float("nan")
print("name\tseed\tpoint\tverified\tused L0..T\trate L3/L4/L5/T\tsucc max S4/S5/ST\tlow {0,-b/2} share L3/L4/L5")
for r in rows:
    used = ",".join(r[f"{s}_used"] for s in ("L0", "L1", "L2", "L3", "L4", "L5", "T"))
    rates = "/".join(r[f"{s}_rate"] for s in ("L3", "L4", "L5", "T"))
    succ = "/".join(r.get(f"{s}_succ_max", "") for s in ("L3", "L4", "L5"))
    ext = "/".join(r.get(f"{s}_low_ext", "") for s in ("L3", "L4", "L5"))
    print(f"{r['name']}\t{r['seed']}\t{r['point']}\t{r['verified']}\t{used}\t{rates}\t{succ}\t{ext}")
print()
print(f"distinct transcripts {len(rows)}, verified {sum(r['verified'] == '1' for r in rows)}, attempts sampled per late stage 4096")
print("max attempts used at any stage:", max(int(r[f"{s}_used"]) for r in rows for s in ("L0", "L1", "L2", "L3", "L4", "L5", "T")))
for s in ("L3", "L4", "L5", "T"):
    lo = min(rows, key=lambda r: f(r, f"{s}_rate"))
    print(f"lowest {s} rate: {lo[f'{s}_rate']} (95% lower {lo[f'{s}_rate_lo95']}) on {lo['name']} seed {lo['seed']}; 1/40 = 0.025")
for s, t in THRESH.items():
    hi = max(rows, key=lambda r: f(r, f"{s}_succ_max"))
    over = sum(int(r.get(f"{s}_succ_over") or 0) for r in rows)
    n = sum(int(r.get(f"{s}_succ_n") or 0) for r in rows)
    m = max(f(r, f"{s}_succ_max") for r in rows)
    print(f"largest successor of an admitted {s} attempt: {int(m)} on {hi['name']} seed {hi['seed']}, threshold {t}, room {(t - m) / t:.2%}; over threshold {over} of {n}")
for s in ("L3", "L4", "L5"):
    lo = max(rows, key=lambda r: abs(f(r, f"{s}_low_ext") - f(r, f"{s}_low_ext_uniform")) if r["name"] not in ("zero", "zero_pt_zero") else -1)
    tv = max(f(r, f"{s}_low_tv") for r in rows if not r["name"].startswith("zero"))
    print(f"{s} low digit, nonzero inputs: largest |share in {{0,-b/2}} - 2/b| on {lo['name']} ({lo[f'{s}_low_ext']} vs {lo[f'{s}_low_ext_uniform']}); largest TV from uniform {tv}")
