#!/usr/bin/env python3
"""Referee checks of completeness.md tables against chain.log and runs/results.tsv.

Usage (from offset/): python3 -I referee-completeness/check_tables.py > referee-completeness/check_tables.log
"""
import csv
import re
import statistics
import sys
from pathlib import Path

OFF = Path(sys.argv[1]) if len(sys.argv) > 1 else Path.cwd()
log = (OFF / "completeness/chain.log").read_text()

print("## Cheapest closing configuration per weight model (allowance > 0), from chain.log")
blocks = {"free": log.split("## Per configuration")[1].split("## Sensitivity")[0]}
for model in ("planes", "same"):
    blocks[model] = log.split(f"weight model '{model}'")[1].split("##")[0]
for model, text in blocks.items():
    rows = []
    for name, extra, allow in re.findall(r"^(\S[^\n]*?) \(\+([\d,]+) B\):.*?allowance (-?[\d.]+)", text, re.M):
        rows.append((int(extra.replace(",", "")), name, float(allow)))
    if model == "free":
        for name, extra in re.findall(r"^(L4x1\.02[^:\n]*|published): caps .*?\(\+([\d,]+)\)", text, re.M):
            allow = float(re.search(re.escape(name) + r": caps.*?allowance for [^:]*: (-?[\d.]+)", text, re.S).group(1))
            rows.append((int(extra.replace(",", "")), name, allow))
    closing = sorted(r for r in rows if r[2] > 0)
    print(f"{model}: cheapest closing {closing[0] if closing else None}; all closing at that price:",
          [r for r in closing if r[0] == closing[0][0]])

print("\n## Measured quantities (runs/results.tsv, distinct transcripts)")
rows = {r["transcript"]: r for r in csv.DictReader(open(OFF / "runs/results.tsv"), delimiter="\t")}.values()
nz = [r for r in rows if float(r["L3_succ_mean"]) > 0]
for col, label in (("L3_src", "E(S_3)"), ("L3_succ_mean", "per-transcript mean E(S_4)"),
                   ("L4_succ_mean", "per-transcript mean E(S_5)"), ("L5_succ_mean", "per-transcript mean E(S_T)")):
    v = [float(r[col]) for r in nz]
    print(f"{label}: mean {statistics.mean(v):,.0f}, max {max(v):,.0f}, sd across transcripts {statistics.pstdev(v):,.0f}")
for st in ("L3", "L4", "L5", "T"):
    tried = sum(int(r[st + "_tried"]) for r in rows)
    rng = sum(int(r[st + "_range_fail"]) for r in rows)
    cap = sum(int(r[st + "_cap_fail"]) for r in rows)
    worst = max(1 - float(r[st + "_rate"]) for r in rows)
    print(f"{st}: {tried} attempts, range fails {rng}, cap fails {cap}, worst per-transcript reject rate {worst:.4f}")
for st in ("L0", "L1", "L2"):
    print(f"{st}: transcripts using more than one nonce: {sum(int(r[st + '_used']) > 1 for r in rows)} of {len(rows)}")
