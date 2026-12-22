import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

import activity_price as core
from activity_price import BUDGET, FEES, basis, vertices
from assembly_base import placement, preliminary, reserve, slices
from finish import total_price
from levels import COUNTS, DECREASE, RANGE
from packfit import DEN

assert __debug__
data = defaultdict(list)


def setup(k):
    core.load(k)
    priors = [[Q(a) for a in r] for r in json.loads(Path("exact.json").read_text())]
    assert len(priors) == 19
    for h in RANGE[1:]:
        for s, j, ready, b, label, r, rate, z, rule in json.loads(
            Path("prices" + str(h) + ".json").read_text()
        ):
            assert s == k and ready == 0 and label == "branch" and r in FEES
            top, *coeff, u, v = rule
            assert len(coeff) == 14 and min(*coeff, u, v) >= 0 and u + v == rate
            amounts = [
                ceil(
                    Q(top, DEN) + sum(w * a for w, a in zip(coeff, p[1:], strict=True))
                )
                - v * DECREASE * COUNTS.get(h, 0)
                for p in priors
            ]
            data[h, j].append((FEES.index(r), rate, amounts, v))


import dense_price


def narrow(A, b, live, early, i, first, j=-1, second=None):
    _, T, m, e = first
    good = i % 128 >= 3 and 0 not in A
    gains = slices(b, False).copy()
    if j >= 0:
        _, V, w, d = second
        T = T | V
        m = m | w
        e = e | d
        good = good and j % 128 >= 3
        if b >= 3 or j < 384:
            for y, a in slices(j // 128, False).items():
                gains[y] = max(gains.get(y, 0), a)
    else:
        root = (16768 + 11 * i) // 256
        if root == (16778 + 11 * i) // 256 and 55 <= root <= 81:
            gains[24] = max(gains[24], 9519)
    if good:
        for y, a in [(52, 8321), (55, 9419)]:
            gains[y] = max(gains.get(y, 0), a)
    all_hard = T | {(28 + 8 * r + v) % 64 for r in live for v in range(8)} | {early}
    _, soft, F = basis(False, b)
    choices = [1] if j < 0 else [1, 2, 3] if b == j // 128 else [2, 3]
    total = {v: 0 for v in choices}
    for x in F:
        y = x ^ 32
        gain = gains.get(y, 0)
        kind = soft.get(y, 0)
        if y in e:
            gain = max(gain, 8231)
            if BUDGET[2] < BUDGET[kind]:
                kind = 2
        if y in m:
            gain = max(gain, 7801)
            if BUDGET[1] < BUDGET[kind]:
                kind = 1
        if y in all_hard:
            kind = 9
        for c in choices:
            total[c] += dense_price.extra(
                A, b, x, int(x in all_hard), kind, gain, c, i if j < 0 else -1
            )
    return max((q, c) for c, q in total.items())


def refine(key, cut):
    _score, A, b, live, early, i = key
    entries = [v for h in range(b, 8) for v in vertices(A, h)]
    first = next(v for v in entries if v[0] == i)
    best = (*narrow(A, b, live, early, i, first), -1)
    _, T, m, e = first
    for second in entries:
        j, V, w, d = second
        if j <= i:
            continue
        simple = placement(
            A,
            False,
            b,
            live,
            early,
            i,
            T | V,
            m | w,
            e | d,
            safe=i % 128 >= 3 and j % 128 >= 3 and 0 not in A,
            other=(slices(j // 128, False),) if b >= 3 or j < 384 else (),
        )
        if simple <= max(cut, best[0]):
            best = max(best, (simple, 0, j))
            continue
        s, c = narrow(A, b, live, early, i, first, j, second)
        assert s <= simple
        best = max(best, (s, c, j))
    return best


def solve(k):
    setup(k)
    dense_price.index(data)
    raw = []
    full = []
    count = 0
    for mask in range(1, 256):
        A = tuple(i for i in range(8) if mask >> i & 1)
        for whole in [False, True]:
            entries = preliminary(A, whole)
            count += bool(entries)
            (full if whole else raw).extend(entries)
    assert count == 497
    best = max(full), 0, -1
    print(
        "full",
        len(full),
        max(full),
        "preliminary",
        len(raw),
        max(raw),
        "reserve",
        reserve,
        flush=True,
    )
    n = 0
    for key in sorted(raw, reverse=True):
        if key[0] <= best[0][0]:
            break
        n += 1
        z, c, j = refine(key, best[0][0])
        assert z <= key[0]
        if z > best[0][0]:
            best = ((z, *key[1:]), c, j)
            print("new", n, best, flush=True)
    print(
        "final",
        n,
        best,
        "integrated",
        total_price(best[0][0] + reserve, Q(k, 16)),
        flush=True,
    )


if __name__ == "__main__":
    solve(int(sys.argv[1]))
