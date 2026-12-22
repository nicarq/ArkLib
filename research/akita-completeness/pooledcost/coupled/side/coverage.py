from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, ceil, isqrt
from parity import layers, kraw
from lowprofile import check_layout, SEL, THRESHOLDS
from low import rates, proxy, odd_direct
import json


def check_layers():
    total = 0
    for n, k in layers():
        assert 0 < k <= 31 and k <= n <= 128
        assert total + comb(n + 1, k) > 2**98 >= total + comb(n, k)
        total += comb(n, k)
        p = [1, n - 2 * k]
        for j in range(1, n):
            a = (n - 2 * k) * p[-1] - (n - j + 1) * p[-2]
            assert a % (j + 1) == 0
            p.append(a // (j + 1))
        assert all(
            kraw(n, k, j) * comb(n, j) == p[j] * comb(n, k) for j in range(n + 1)
        )
    assert total == 2**98
    print("exact colex layers and symmetric polynomial recurrence verified")


def check_packing():
    out = [None] * 128
    for k in range(16):
        out[k] = (4 * k,)
        out[k + 64] = (4 * k + 64,)
        for j in [1, 2, 3]:
            out[k + 16 * j] = out[k + 64 + 16 * (4 - j)] = (
                4 * k + j,
                4 * k + 64 + 4 - j,
            )
    counts = Counter(out)
    assert sum(1 for key, c in counts.items() if c == len(key) == 1) == 32
    assert sum(1 for key, c in counts.items() if c == len(key) == 2) == 48
    assert sorted(u for key in counts for u in key) == list(range(128))
    assert all(max(key) // 16 - min(key) // 16 <= 4 for key in counts)
    print("verified all packing parities, disjoint groups and singleton spans")


def check_choices():
    active_cases = 0
    choices = Counter()
    for bits in range(1, 256):
        active = [b for b in range(8) if bits >> b & 1]
        for j in range(512):
            p = 171 * j % 512
            k = p % 16
            edge = p // 16 == 8
            assert edge == (j in range(384, 430, 3))
            if len(active) == 8:
                b = 2 if k != 0 else 3
                assert (8 * k - 16 * ((6 + b) % 8)) % 128 != 0
                tag = 1
            elif edge:
                b = min(active)
                tag = 2
            else:
                chunks = [(a + 2) % 8 in active for a in range(8)]
                t = next(u for u in range(7) if chunks[u] != chunks[u + 1])
                b = (2 + t + (not chunks[t])) % 8
                tag = 0
                plane = (6 + b) % 8
                if chunks[t]:
                    assert plane < 7 and not chunks[plane + 1]
                else:
                    assert plane > 0 and not chunks[plane - 1]
            assert b in active
            c0 = 152 + (6 + b) // 8
            c = c0 + (11 * (p // 16) - c0) % 32
            assert (c in [152, 184]) == edge
            assert (48 * c + k) % 512 == p
            choices[tag] += 1
            active_cases += 1
    print(
        "checked b and channel choice for",
        active_cases,
        "activity masks and columns",
        dict(choices),
    )
    for plane, side in product(range(8), ["left", "right", "none"]):
        if plane == 0 and side == "left" or plane == 7 and side == "right":
            continue
        for a in range(8):
            for b in range(a, 8):
                first = -b if side == "left" else -a
                n = 16 if side != "none" else (12 if b - a <= 4 else 9)
                for g in range(first, n + first):
                    target = g + (b if side == "left" else a)
                    assert 0 <= target < 16
                    for tap in range(a, b + 1):
                        row = tap + g
                        assert (
                            0 <= row < 16
                            or side == "left"
                            and -7 <= row < 0
                            or side == "right"
                            and 16 <= row < 23
                        )
                        assert 0 <= 16 * plane + row < 128
    print("verified the one-sided filter windows for every tap span")


def ceil_root(x):
    return 0 if x == 0 else isqrt(ceil(x) - 1) + 1


def compare(rows):
    assert len(rows) == 3
    for name, row in zip(["interior", "all eight", "edge"], rows):
        assert row[-1] == 0
        m = proxy(row)
        assert min(m) >= 0 and sum(m) == 1
        assert all(
            sum(p * max(0, 224 * (x * x - u)) for x, p in enumerate(m))
            == F(row[j], 10**5)
            for j, u in enumerate(THRESHOLDS)
            if j % 2 == 0
        )
        print(name, "ceilings, raw and then reached submeasure")
        print("center, hinge, positive second norm, full centered norm")
        for t in [
            0,
            896,
            3584,
            4816,
            6000,
            7000,
            8000,
            8064,
            9000,
            9520,
            9632,
            10000,
            11000,
            12000,
            13000,
            14000,
            14336,
        ]:

            def moment(f):
                return sum(p * f(224 * i * i - t) for i, p in enumerate(m))

            h = moment(lambda z: max(0, z))
            h2 = moment(lambda z: max(0, z) ** 2)
            second = moment(lambda z: max(t**2, z**2))
            assert second >= h2
            print(
                t,
                *[
                    v
                    for s in [1, SEL]
                    for v in (ceil(s * h), ceil_root(s * h2), ceil_root(s * second))
                ],
            )


if __name__ == "__main__":
    check_layout()
    check_choices()
    check_layers()
    check_packing()
    assert odd_direct() == json.load(open("odd.json"))
    print("verified odd-sign offset maxima by a second convolution")
    rows = json.load(open("low.json"))
    assert rows == rates()
    compare(rows)
