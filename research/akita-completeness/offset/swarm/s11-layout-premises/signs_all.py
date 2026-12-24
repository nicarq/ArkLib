#!/usr/bin/env python3
"""Sign statistics of the masks of every fold level (6 is T) over every dumped transcript.

usage: signs_all.py DUMP_DIR...
For each transcript: decode nothing, read the masks the fold used (L*_chal.txt of the kept nonce).
"""
import math
import sys

LV = range(7)
tot = {h: [0, 0] for h in LV}
slot = {h: None for h in LV}
pair = {h: [0, 0] for h in LV}
posneg = {h: {} for h in LV}
rows = []
for D in sys.argv[1:]:
    log = [l.rstrip("\n").split("\t") for l in open(f"{D}/log_prover.tsv")]
    for h in LV:
        nonce = [c for l in log if l[1] == "KEPT" and f"level={h}" in l for c in l if c.startswith("nonce=")][0].split("=")[1]
        masks = [[(int(p), int(c)) for p, c in (e.split(":") for e in line.strip().split(","))] for line in open(f"{D}/L{h}_n{nonce}_chal.txt")]
        w = len(masks[0])
        assert all(len(m) == w for m in masks)
        assert all(sorted(abs(c) for _, c in m) == [1] * 31 + [2] * (w - 31) for m in masks)
        if slot[h] is None:
            slot[h] = [[0, 0] for _ in range(w)]
        plus = 0
        for m in masks:
            signs = [1 if c > 0 else 0 for _, c in m]
            plus += sum(signs)
            for i, s in enumerate(signs):
                slot[h][i][0] += s; slot[h][i][1] += 1
            for a, b in zip(signs, signs[1:]):
                pair[h][0] += a == b; pair[h][1] += 1
            for (p, _), s in zip(m, signs):
                e = posneg[h].setdefault(p, [0, 0]); e[0] += s; e[1] += 1
        n = len(masks) * w
        tot[h][0] += plus; tot[h][1] += n
        rows.append((D.rstrip("/").split("/")[-1], h, len(masks), w, plus, n, (plus - n / 2) / math.sqrt(n / 4)))
zs = [r[6] for r in rows]
print(f"per-transcript, per-level z-scores: {len(zs)} values, min {min(zs):+.2f}, max {max(zs):+.2f}, "
      f"mean {sum(zs) / len(zs):+.3f}, mean square {sum(z * z for z in zs) / len(zs):.3f} (1 if fair)")
for r in rows:
    print(f"{r[0]:<12} L{r[1]}: masks {r[2]}, weight {r[3]}, plus {r[4]} of {r[5]}, z = {r[6]:+.2f}")
for h in LV:
    plus, n = tot[h]
    z = (plus - n / 2) / math.sqrt(n / 4)
    chi_slot = sum((a - b / 2) ** 2 / (b / 4) for a, b in slot[h])
    chi_pos = sum((a - b / 2) ** 2 / (b / 4) for a, b in posneg[h].values())
    agree, m = pair[h]
    print(f"TOTAL L{h}: {len(sys.argv) - 1} transcripts, plus {plus} of {n} sign bits ({plus / n:.5f}), z = {z:+.2f}; "
          f"chi-square over {len(slot[h])} sign-bit slots = {chi_slot:.1f} (mean {len(slot[h])} if fair); "
          f"chi-square over {len(posneg[h])} positions = {chi_pos:.1f} (mean {len(posneg[h])} if signs are fair at every position); "
          f"adjacent-slot agreement {agree} of {m} ({agree / m:.5f}, z = {(agree - m / 2) / math.sqrt(m / 4):+.2f})")
