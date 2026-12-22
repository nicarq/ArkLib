from fractions import Fraction as F
from math import ceil
from lowprofile import THRESHOLDS, tilt, parameters
import json
from collections import Counter


def odd_direct():
    target = [[0] * 32 for t in THRESHOLDS]

    def rec(a, h, p):
        for row, t in zip(target, THRESHOLDS):
            row[h] = max(
                row[h],
                max(
                    sum(
                        n * max(0, ((v + k + 8) % 16 - 8) ** 2 - t)
                        for v, n in p.items()
                    )
                    for k in range(16)
                ),
            )
        if h == 31:
            return
        for k in range(a, 8, 2):
            q = Counter()
            for v, n in p.items():
                q[(v + k) % 16] += n
                q[(v - k) % 16] += n
            rec(k, h + 1, q)

    rec(1, 0, {0: 1})
    return target


def calculate(row, base, e, s):
    r = F(base, 100)
    knots = [(r**h, F(y, 2**h)) for h, y in enumerate(row)]
    candidates = [F(0)]
    for h, (u, b) in enumerate(knots):
        for v, d in knots[h + 1 :]:
            if b >= d:
                candidates.append((b - d) / (u - v))
    exp = tilt(r, e, s)
    best = 10**6
    for m in candidates:
        val = max(z + m * (exp - w) for w, z in knots)
        if val < best:
            best = val
    return ceil(best * 224 * 10**5)


def rates():
    tab = json.load(open("odd.json"))
    answer = []
    for (e, s), bases in zip(
        parameters(),
        [
            [87, 87, 87, 86, 85, 83, 80, 80, 1],
            [87, 87, 87, 86, 85, 83, 80, 80, 1],
            [88, 88, 88, 88, 87, 85, 83, 83, 1],
        ],
    ):
        out = []
        for row, r in zip(tab, bases):
            out.append(calculate(row, r, e, s))
        answer.append(out)
    return answer


def proxy(ys):
    slopes = [
        F(ys[i] - ys[i + 2], 10**5 * 224 * (4 * i + 4))
        for i in range(0, 8, 2)
        for _ in range(2)
    ]
    probs = [x - y for x, y in zip([F(1)] + slopes, slopes + [F(0)])]
    print("probs", *[round(float(x), 6) for x in probs])
    return probs


def verify(rows):
    out = []
    for row in rows:
        probs = proxy(row)
        assert min(probs) >= 0
        assert sum(probs) == 1
        out.append(probs)
    return out


if __name__ == "__main__":
    import sys

    if "--build" in sys.argv:
        json.dump(rates(), open("low.json", "w"))
    grades = json.load(open("low.json"))
    assert grades == rates()
    for xs in grades:
        print(xs)
    verify(grades)
