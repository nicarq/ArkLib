"""Check the per-attempt successor energy against proofs that keep another admitted nonce.

usage: python3 valcheck.py RUNS_DIR
val_base keeps the first admitted nonce everywhere; val_pickL keeps a later one at level L
(BAD_PICK). The prediction E(kept) - P(kept) + P(attempt) uses only val_base.
"""
import gzip
import os
import re
import sys

runs = sys.argv[1]


def lines(name):
    return gzip.open(os.path.join(runs, name, "err.log.gz"), "rt").read().splitlines()


def src(name):
    out = open(os.path.join(runs, name, "out.log")).read().splitlines()
    vals = [re.search(r"source_l2_sq=(?:Some\()?(\w+)", l).group(1) for l in out if "response model sample" in l]
    return [None if v == "None" else int(v) for v in vals]


base = {}
for l in lines("val_base"):
    if l.startswith("BADATT"):
        k = dict(re.findall(r"(\w+)=(-?[\w.]+)", l))
        base[(int(k["level"]), int(k["nonce"]))] = int(k["plane_packed"])
e_base = src("val_base")
for level in (3, 4, 5):
    name = f"val_pick{level}"
    kept = next(int(re.search(r"selected=(\d+)", l).group(1)) for l in lines(name) if l.startswith(f"BADPROBE level={level} "))
    predicted = e_base[level + 1] - base[(level, 0)] + base[(level, kept)]
    actual = src(name)[level + 1]
    print(f"level {level}: kept nonce {kept}, predicted successor {predicted}, prover {actual}, difference {actual - predicted}")
