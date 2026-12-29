from math import factorial

from extraction import F, level0, pair, words
from local import panels

assert __debug__


def pi():
    def atan(a, n):
        return sum(F((-1) ** j, (2 * j + 1) * a ** (2 * j + 1)) for j in range(n))

    lo = 16 * atan(5, 10) - 4 * atan(239, 9)
    hi = 16 * atan(5, 9) - 4 * atan(239, 10)
    assert 3 < lo < hi < 4
    return lo, hi


def sine(t, n):
    return sum((-1) ** j * t ** (2 * j + 1) / factorial(2 * j + 1) for j in range(n))


def digit_rms(n, cap):
    lo, hi = pi()
    z = hi / 2
    assert (
        z < 2 and sum((-1) ** j * z ** (2 * j) / factorial(2 * j) for j in range(5)) > 0
    )
    total = F(1)
    for h in range(1, 16):
        y = F(min(h, 16 - h), 16)
        a = sine(y * hi, 5)
        inv = F(0)
        for r in range(n):
            x = F(16 * r + h, 16 * n)
            t = min(x, 1 - x)
            b = sine(t * lo, 6)
            assert 0 < b <= 1
            inv += 10**12 // b
        total += (a * (inv + n) / (n * 10**12)) ** 2
    assert total < 16 * cap
    print("rms square", n, float(total / 16), float(cap))
    return cap


def digits():
    a = digit_rms(16, F(474, 100))
    b = digit_rms(256, F(1161, 100))
    assert (a * b) ** 512 < 2 ** (512 * 12 - 3180)
    return 3180


def phase_windows():
    for t in range(66, 109):
        s = (256 * t - 16768) * 8
        e = s + 2048
        assert words(t) >= 185 and (e + 10) // 11 - s // 11 <= 188
    for j in range(512):
        rows, f = panels(j)
        allrows = [t for t in rows if 66 <= t <= 108]
        _, _, _, o = pair(j)
        assert f <= 17 and len(allrows) <= 11
        assert len(o.intersection(allrows)) <= 3
        assert any(words(t) == 186 and t not in o for t in allrows)


def direct(P, delta):
    c = 3072 - 4 * P - 44 * delta
    assert c >= 364
    n = 2637 // (c - 144)
    assert 256 * c - 2558 > 32 * 8 * 511 // 2 + 200
    assert n < 30
    rank = 1024 * (P - 64) - 2558 - 128 * 27 - 11 * 188 * n - 11 * 1024 * delta
    margin = 2 * rank - 32 * (128 + 9 * n) - 7
    assert margin > 500
    return margin


def extraction(P, delta, digit_saving, mode):
    c = 3072 - 4 * P - 44 * delta
    assert c > 144
    n = 2637 // (c - 144)
    t = 0
    for x in range(1, n + 1):
        assert c > 144 * x + 79
        t = max(t, (2558 - (144 * x + 79) * (x - 1)) // (c - 144 * x - 79))
    assert t <= 2
    bounds = []
    for j in range(512):
        fixed, full, edge, o = pair(j)
        d = 3194 + 128 * fixed
        rows, _ = panels(j)
        fullrows = sorted(
            [r for r in rows if 66 <= r <= 108], key=lambda r: (r in o, -words(r))
        )
        tests = []
        for i, r in enumerate(fullrows):
            a = 4 if mode == "all-open" or mode == "both" else int(r in o)
            m = full - i + (edge if mode == "both" else 0)
            tests.append((words(r), a, m))
        if edge and mode == "both":
            tests.extend([(93, 0, 2), (93, 0, 1)])
        for g, a, m in tests:
            k = g * 256
            G = (
                F(6277, 1000) * (k - d - 1024 * delta)
                - F(683, 1000) * (k + d + t * g * 11)
            ) / 4
            bounds.append(G - 256 * t - 12288 - 2048 * (m + a) + digit_saving)
    return min(bounds)


def test():
    level0()
    phase_windows()
    save = digits()
    for mode, delta, P in [("pair", 15, 241), ("all-open", 10, 241), ("both", 6, 425)]:
        bound = extraction(P, delta, save, mode)
        assert bound > 290
        print(mode, delta, "small P", float(bound))
    for P in range(426, 513):
        c = 3072 - 4 * P - 44 * 6
        n = 2637 // (c - 144)
        R = 1024 * (P - 320) - 2558 - 128 * 28 - 5 * 256 - 11 * 93 * n - 11 * 1024 * 6
        assert 2 * R - 32 * (128 + 9 * n) - 7 > 500
    assert 45 * F(1, 2**290) < F(1, 2**284)
    for delta in range(16):
        print("direct", delta, min(direct(p, delta) for p in range(242, 513)))


if __name__ == "__main__":
    test()
