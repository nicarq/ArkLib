from collections import Counter
from functools import cache
from math import comb, log2

assert __debug__


@cache
def multinom(v):
    m = 1
    n = 0
    for a in v:
        n += a
        m *= comb(n, a)
    return m


def pairs():
    total = multinom((23, 31, 10)) << 41
    out = Counter()
    for a in range(11):
        for b in range(11 - a):
            for c in range(11 - a):
                for d in range(min(31 - b, 31 - c) + 1):
                    e, f, g, h = 10 - a - b, 10 - a - c, 31 - c - d, 31 - b - d
                    r = 23 - e - g
                    if r < 0:
                        continue
                    p = total * multinom((a, b, e)) * multinom((c, d, g)) * multinom(
                        (f, h, r)
                    ) << (f + h)
                    for k in range(a + 1):
                        m = p * comb(a, k)
                        for j in range(b + c + 1):
                            M = m * comb(b + c, j)
                            for i in range(d + 1):
                                out[
                                    (
                                        r + a - k + d - i,
                                        g + h + b + c - j,
                                        e + f + i,
                                        j,
                                        k,
                                    )
                                ] += M * comb(d, i)
    assert sum(out.values()) == total**2
    return out


if __name__ == "__main__":
    z = 0
    for v, t in pairs().items():
        n = multinom(v) << (64 - v[0])
        assert t % n == 0
        z += t * (t // n)
    print(512 - log2(z))
    assert z << 158 < 1 << 512
    assert (z << 2) < (1 << 354) * 3
    assert comb(64, 31) * comb(33, 10) >= 1 << 87
    assert 2**32 - 99 > 2**31
    assert (z * z) << 317 < 1 << 1024
