"""Summarise runs of run.sh into one TSV row per run.

usage: python3 analyze.py RUN_DIR... > results.tsv

Levels 0..6 are L0..L5 and T. For an admitted attempt at L3, L4 or L5 the successor input
energy is E(sel) - P(sel) + P(att): E(sel) is the next level's source_l2_sq printed by the
prover for the kept nonce, P the tensor-packed energy of the attempt's response digit planes
(fold.rs, record_response_planes). The openings and images of the successor are fixed before
the search of the level (referee.md item 1), so only P changes between attempts.
"""
import gzip
import math
import os
import re
import sys

NAME = ["L0", "L1", "L2", "L3", "L4", "L5", "T"]
THRESH = {3: 25_033_103, 4: 47_009_140, 5: 36_624_205}  # floor(cap/31) of L4, L5, T
DENSE = {3: 23_484_000, 4: 44_380_400, 5: 34_489_200}  # referee.md 2.3, 100 dense runs


def kv(line):
    return dict(re.findall(r"(\w+)=(?:Some\()?(-?[\w.]+)\)?", line))


def wilson_low(k, n, z=1.96):
    if n == 0:
        return float("nan")
    p = k / n
    d = 1 + z * z / n
    c = p + z * z / (2 * n)
    r = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return (c - r) / d


def hist_summary(h):
    b = len(h)
    n = sum(h)
    if n == 0:
        return dict(ext=float("nan"), tv=float("nan"), lowsq=float("nan"))
    ext = (h[0] + h[b // 2]) / n
    tv = 0.5 * sum(abs(c / n - 1 / b) for c in h)
    lowsq = sum((i - b // 2) ** 2 * c for i, c in enumerate(h)) / n
    return dict(ext=ext, tv=tv, lowsq=lowsq, uni_ext=2 / b, uni_lowsq=(b * b + 2) / 12, n=n)


def run(d):
    spec = open(os.path.join(d, "input.tsv")).read().rstrip("\n").split("\t")
    err = gzip.open(os.path.join(d, "err.log.gz"), "rt", errors="replace").read().splitlines()
    out = open(os.path.join(d, "out.log"), errors="replace").read().splitlines()
    probe, att, hist = {}, {}, {}
    rss = wall = None
    proof = None
    fails = [l for l in err if "exceeded" in l or "panicked" in l or "prover exit" in l]
    for l in err:
        if l.startswith("BADPROBE"):
            k = kv(l)
            probe[int(k["level"])] = k
        elif l.startswith("BADATT"):
            k = kv(l)
            att.setdefault(int(k["level"]), []).append(k)
        elif l.startswith("BADHIST"):
            lev = int(kv(l)["level"])
            m = re.search(r"all=([\d,]+) pass=([\d,]*)", l)
            hist[lev] = ([int(x) for x in m.group(1).split(",")], [int(x) for x in m.group(2).split(",") if x])
        elif "maximum resident set size" in l:
            rss = int(l.split()[0])
        elif l.strip().endswith(" sys") and " real " in l:
            wall = float(l.split()[0])
        elif "proof: native_total=" in l:
            proof = int(re.search(r"native_total=(\d+)", l).group(1))
    src = [kv(l).get("source_l2_sq") for l in out if "response model sample" in l]
    src = [None if s in (None, "None") else int(s) for s in src]
    moments = [kv(l) for l in out if "source moments" in l]
    verified = sum("verify multi threaded OK" in l for l in out)
    row = dict(name=spec[0], spec=spec[1], seed=spec[2], point=spec[3], pick=spec[4] if len(spec) > 4 else "",
               verified=verified, proof_bytes=proof, rss_gb=round(rss / 2**30, 2) if rss else None, wall_s=wall,
               fail=";".join(fails)[:120])
    for lev in range(7):
        p = probe.get(lev)
        if p is None:
            row[f"{NAME[lev]}_used"] = None
            continue
        row[f"{NAME[lev]}_used"] = int(p["selected"]) + 1 if int(p["selected"]) >= 0 else "none"
        row[f"{NAME[lev]}_src"] = src[lev] if lev < len(src) else None
        if lev >= 3:
            tried, passes = int(p["tried"]), int(p["passes"])
            row[f"{NAME[lev]}_tried"] = tried
            row[f"{NAME[lev]}_rate"] = round(passes / tried, 4)
            row[f"{NAME[lev]}_rate_lo95"] = round(wilson_low(passes, tried), 4)
            row[f"{NAME[lev]}_range_fail"] = int(p["range_fail"])
            row[f"{NAME[lev]}_cap_fail"] = int(p["cap_fail"])
    for lev in (3, 4, 5):
        rows = att.get(lev, [])
        sel = int(probe[lev]["selected"]) if lev in probe else -1
        e_next = src[lev + 1] if lev + 1 < len(src) else None
        selrow = next((a for a in rows if int(a["nonce"]) == sel), None)
        if not rows or selrow is None or e_next is None:
            continue
        p_sel = int(selrow["plane_packed"])
        # check: unpacked planes of the kept attempt equal the prover's own z_l2_sq of the successor
        m = moments[lev] if lev < len(moments) else {}
        row[f"{NAME[lev]}_planecheck"] = int(m.get("z_l2_sq", -1)) == int(selrow["plane_unpacked"])
        succ = [e_next - p_sel + int(a["plane_packed"]) for a in rows if a["pass"] == "1"]
        if succ:
            row[f"{NAME[lev]}_succ_mean"] = round(sum(succ) / len(succ))
            row[f"{NAME[lev]}_succ_max"] = max(succ)
            row[f"{NAME[lev]}_succ_over"] = sum(s > THRESH[lev] for s in succ)
            row[f"{NAME[lev]}_succ_n"] = len(succ)
            row[f"{NAME[lev]}_succ_room"] = round((THRESH[lev] - max(succ)) / THRESH[lev], 4)
        if lev in hist:
            hs = hist_summary(hist[lev][1] or hist[lev][0])
            row[f"{NAME[lev]}_low_ext"] = round(hs["ext"], 5)
            row[f"{NAME[lev]}_low_ext_uniform"] = round(hs["uni_ext"], 5)
            row[f"{NAME[lev]}_low_tv"] = round(hs["tv"], 5)
            row[f"{NAME[lev]}_lowsq"] = round(hs["lowsq"], 3)
            row[f"{NAME[lev]}_lowsq_uniform"] = round(hs["uni_lowsq"], 3)
    row["transcript"] = "-".join(str(row.get(f"{NAME[l]}_src")) for l in range(1, 7))
    return row


def main():
    rows = [run(d) for d in sys.argv[1:]]
    keys = []
    for r in rows:
        for k in r:
            if k not in keys:
                keys.append(k)
    print("\t".join(keys))
    for r in rows:
        print("\t".join("" if r.get(k) is None else str(r.get(k)) for k in keys))


if __name__ == "__main__":
    main()
