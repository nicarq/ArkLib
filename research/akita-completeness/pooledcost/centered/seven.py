from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from math import ceil, comb

from cubic import compare
from cubic import report as previous
from geometry import BLOCKS, Q
from repair import layout

from reference import bill, d, earlier, profile


def atom(r):
    N = 44
    h = N * (r - 1) // 2
    cnt = sum(
        (-1) ** j * comb(N, j) * comb(h - j * r + N - 1, N - 1)
        for j in range(h // r + 1)
    )
    p = [1]
    for t in range(N):
        out = [0] * (len(p) + r - 1)
        for j, x in enumerate(p):
            for k in range(r):
                out[j + k] += x
        p = out
    assert cnt == max(p) == p[h]
    return F(cnt, r**N)


def budget(b):
    full, rows, index, qualified = layout(b)
    assert len(qualified) == 44
    N = len(full) * 2048
    top = 0
    groups = 0
    for row in rows.values():
        for ps in row.values():
            layer = {a for j, k in ps if j in full for a in range(8 * k, 8 * k + 8)}
            top += 256 * sum(t % 11 == 10 for t in layer)
            groups += 256 * len(
                {a // 11 for j, k in ps for a in range(8 * k, 8 * k + 8)}
            )
    assert top <= groups <= 190464 and sum(index.values()) <= 195072
    lost = 4 * 2048 if b == 9 else 0
    d = {7: 255, 8: 256 + 255 + 127, 9: 256 + 255}.get(b, 0)
    offset = {
        7: 255 * 32,
        8: 256 * 32 + 2 * 127 * 32 + 3840,
        9: 256 + 2 * 63 * 32 + 4096,
    }.get(b, 0)
    w = (sum(index.values()) + lost) // 4 + 2 * d
    assert (Q + 99) ** groups < 2 * Q**groups
    return N, top, w, offset


def heights():
    p4, p8 = atom(4), atom(8)
    assert p8 < p4 and p4**500 * 2**2111 < 1 and p8**10000 * 2**52567 < 1
    print("peak atoms", p4, p8)
    for b in range(12):
        N, top, w, offset = budget(b)
        bits = (42220 * top + 52567 * (44 * N - top)) // 440000
        margin = bits - 1 - 4 * w - offset
        tolerated = (margin - 98) // 32
        assert margin >= 98 and tolerated >= 0
        print(
            "block",
            b,
            "N",
            N,
            "top",
            top,
            "atom bits",
            bits,
            "width",
            w,
            "offset",
            offset,
            "margin",
            margin,
            "defect",
            tolerated,
        )


def saved():
    slots, w = profile()
    with redirect_stdout(StringIO()):
        prev = previous()
    costs = {}
    for b in range(12):
        saving = []
        for key in slots:
            if key[0] != b or key[1] != "res":
                continue
            vals = []
            for (i,) in slots[key]:
                original, _ = bill("res", w[key], (i,))
                ref, _, norm, _, _ = compare(w[key], i)
                fee = F(1, 2**150) + w[key] * F(1, 2**97) * norm
                vals.append(d * original - earlier * (ref + fee))
            saving.append(min(vals))
        assert min(saving) > 0
        costs[b] = sorted(saving)
    singles = list(range(6)) + list(range(7, 12))
    high = prev - sum(sum(costs[b][:6]) for b in range(6, 10))
    for delta in range(3):
        bonus = sorted(costs[b][0 if b in BLOCKS else 6] for b in singles)[
            : 11 - 2 * delta
        ]
        val = high - sum(bonus)
        print(
            "global deficiency",
            delta,
            "extra",
            24 + len(bonus),
            "reference ppb",
            ceil(val * 10**9),
            "remaining",
            4000000 - ceil(val * 10**9),
        )
        if delta == 0:
            val -= costs[6][6]
            print(
                "constant full-rank extra 36 reference ppb",
                ceil(val * 10**9),
                "remaining",
                4000000 - ceil(val * 10**9),
            )


def windows():
    touched = Counter()
    for i in range(1024):
        blocks = set()
        for j in range(11):
            x = (16768 + 11 * i + j) % 256
            blocks.update((3 * x + t) // 64 for t in range(3))
        touched[len(blocks)] += 1
    print("number of blocks touched per product", dict(touched))
    assert max(touched) == 2
    cur = (256 + 2048 + 8 * 256) * 11
    assert cur == 47872
    assert (64 * 7 // 3 - 128) * 2048 < cur
    cur += 256 * 11 + 8 * 256 * 32
    assert cur == 116224 and ((64 * 7 + 63) // 3 - 127) * 2048 < cur
    cur += 256 * 32 + 2 * 128 * 11
    end = ((64 * 8 + 63) // 3 - 127) * 2048
    assert end - cur == 3840 and cur + 128 * 32 - end == 256
    assert ((64 * 9) // 3 - 128) * 2048 == end


if __name__ == "__main__":
    windows()
    heights()
    saved()
