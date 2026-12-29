from functools import cache

from ngradetail import events, indices, knots, limit, merge, slots
from otrig import evaluate

assert __debug__
BASE = (6500, 7000, 7500, 8000, 8500, 9000, 10000, 11000, 12000)
MASS = 161


@cache
def tails(j):
    z = (12, 19, 25, 29, 33, 36, 41, 45, 49)
    ans = dict(zip(BASE, z))
    bs = {0: [(66, 5, 0), (66, 0, 0)], 1: [], 2: [(62, 11, 3)], 3: [(60, 13, 5)]}[j]
    for b in bs:
        _, v = evaluate(j, b)
        for t, d in zip(range(9000, 14001, 500), v):
            ans[t] = max(d, ans.get(t, 0))
    return sorted(ans.items())


def count(b):
    out = {n: [0] * 4 for n in knots}
    for side, c in [(23, 10), (29, 5)] if b else [(29, 1)]:
        rs = {23: (1, 2, 4, 6, 9, 12), 29: (1, 2, 3, 4, 6, 9)}[side]
        ix = indices(slots(side, rs, True))
        data, _ = merge(side, b, c, 1, True)
        for n in knots:
            v = [limit(row) for row in data[n]]
            for k, r in enumerate(ix):
                j = (3 * k + 2) % 512
                if j < 96 or 112 <= j < 240:
                    out[n][min(j % 8, 3)] += c * v[r]
    return out


def gates(b):
    data = count(b)
    out = {}
    for n in knots:
        out[n] = []
        for j, m in enumerate(data[n]):
            out[n].append(
                next((t for t, h in tails(j) if m << MASS <= 1 << (192 + b + h)), 14337)
            )
    return out


if __name__ == "__main__":
    assert 4 * len(knots) * len(events) < 2**10
    for b in events:
        for n, x in gates(b).items():
            print(b, n, *x, flush=True)
