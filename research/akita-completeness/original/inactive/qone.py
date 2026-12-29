from fractions import Fraction as F
from math import comb, isqrt

assert __debug__
q = 2**32 - 99
D = 2048
density = F(2**32, q) ** 256
scale = 2**64


def deficiency(n, k):
    if k <= 0:
        return 1
    if k >= 128:
        return F(1, scale)
    p = F(1, 2**128)
    for u in range(k + 1):
        v = k - u
        m = (128 - u) // v if v else 0
        atom = F(comb(2 * m, m), 4**m) ** v
        p += (u + 1) * comb(127 - u, v) * atom ** (n - 1) / 2 ** (u * n)
    return min(1, F(1 + isqrt(int(scale**2 * p)), scale))


def advance(dist, n):
    tail = [F(1)]
    for k in range(1, 256):
        tail.append(min(tail[-1], deficiency(n, k)))
    out = [F(0)] * 256
    for c, w in enumerate(dist):
        if not w:
            continue
        for j in range(c // 2, c + 1):
            a = tail[max(0, 2 * j - c)]
            b = tail[2 * j + 2 - c] if j < c else 0
            out[j] += w * (a - b)
    assert min(out) >= 0 and sum(out) == 1
    return out


def raw(i):
    return set(range(16768 + 11 * i - 109 * 256, 16779 + 11 * i - 109 * 256))


def run():
    for a in range(1013, 1024):
        assert min(raw(a)) >= 2 and max(raw(a)) < 128
        for b in range(a + 1, 1024):
            assert len(set(range(2, 32)) - raw(a) - raw(b)) >= 8
    assert min(raw(1016)) >= 32 and raw(1015) == set(range(29, 40))
    assert (
        min(max(min(128 * i + 1, 1792), 1791 - (128 * i + 127)) for i in range(16))
        >= 832
    )
    for h in range(8):
        assert {(8 * i + h) % 11 for i in range(11)} == set(range(11))
    mask = F(comb(80, 31) + comb(64, 31), 2**98)
    central = 16 * q**128 * F(8 ** (11 * D - 7104), q**D)
    assert central < F(1, 2**5000)

    def line(d):
        return F(8 ** (8 * 10 - 10 + d) * 5**7, q**8)

    dist = [F(0)] * 255 + [F(1)]
    for n in (3, 3, 4, 4):
        dist = advance(dist, n)
    translated = sum(dist[25:])
    pure = F(1, 2**128) + F(comb(127, 2), 2**30)
    assert translated < F(35, 10**7)
    charged = max((24 - 4 * d) * F(line(d) - line(0), d) for d in range(1, 5))
    high = max(translated + 256 * line(0) + charged, pure + line(1))
    eight = F(2**32, q) ** 8 * F(5, 4) ** 8 * F(8, 5 * 8**7)
    assert eight < F(455, 10**8) < high
    total = mask + central + 2 * line(1) + F(1, 2**1136) + density * high
    print("mask, line, pure, translated, high, total")
    print(*(float(t) for t in (mask, line(1), pure, translated, high, total)))
    assert total < F(13, 10**6)


if __name__ == "__main__":
    run()
