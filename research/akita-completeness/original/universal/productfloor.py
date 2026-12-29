from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb

import middledeficit as md
from shortproduct import COUNT, DEN, ROOT, STEP, TABLES

assert __debug__
_Q = 2**32 - 99
_STEP = 32
_UNIT = 1 << 190
_Y0 = 125280


def _histogram(ncols):
    first = Counter(a * a for a in range(-8, 8))
    second = Counter(2 * a * a for a in range(-8, 8))
    denom = Counter()
    numer = Counter()
    for a, n in first.items():
        for b, m in second.items():
            denom[a + b] += n * m
            numer[a + b] += ncols * (160 * a + 480 * b) * n * m
    assert denom[0] == 1
    terms = [(k, v + k * denom[k], denom[k]) for k, v in numer.items() if k]
    terms.sort()
    values = [1]
    lo, hi = (20512, 30720) if ncols == 1 else (65024, 86016)
    for n in range(1, hi):
        z = sum((a - n * b) * values[n - k] for k, a, b in terms if k <= n)
        v, rem = divmod(z, n)
        assert not rem and v >= 0
        values.append(v)
    hist = [(t, sum(values[t : t + _STEP])) for t in range(lo, hi, _STEP)]
    assert sum(n for t, n in hist) <= 16 ** (640 * ncols)
    return hist


@cache
def _power(rate, n):
    if n == 0:
        return _UNIT
    a = _power(rate, n // 2)
    w = a * a // _UNIT
    if n % 2:
        w = w * (STEP + rate) // STEP
    return w


@cache
def _lower(total):
    d = F(257, 256) ** 432 * F(41, 40) ** 80 * 40**3
    assert (COUNT, DEN) == ((432, 80), (256, 40)) and len(TABLES) == 11
    ans = _UNIT
    for k, rate, _, c, b, *_ in TABLES:
        assert k >= 3 and total >= 3 * c
        ans = min(
            ans, (_power(rate, total - 3 * c) * d.denominator) // (d.numerator << b)
        )
    return ans


@cache
def _four_scores():
    rows = (ROOT.parent / "l3/direct12.txt").read_text().splitlines()
    scores = []
    prev = 0
    for i, row in enumerate(rows):
        t, p = map(int, row.split())
        assert t == 50 * i and prev <= p
        z = max(F(41, 100), F(p, 1920000000))
        lower = 4 * F(2, 65) * F(59, 65) ** 3 * z**34 * F(41, 100) ** 102 / F(17, 100)
        scores.append(min(_UNIT, int(_UNIT * lower)))
        prev = p
    assert prev == 512 * 10**9
    return scores


def _four(v):
    scores = _four_scores()
    return scores[min(len(scores) - 1, (v + 49) // 50)]


@cache
def _mixed(v):
    return min(_lower(v), _four((v + 2) // 3))


def _grid(hist, ncols, price, bits, slope):
    lo = _Y0 * ncols // 3 - slope
    hi = lo + 160 * _STEP
    worst = 10**9
    for y in range(lo, hi + 1, _STEP):
        end = y + _STEP if y < hi else ncols * 71680
        s = sum(n * price(y + t) for t, n in hist)
        den = _UNIT * 16 ** (640 * ncols) * (end - lo)
        num = (s << bits) * slope
        worst = min(worst, num * 1000000 // den)
        assert num >= den, (y, end, num * 1000000 // den)
    assert lo > 0 and hi <= ncols * 71680
    assert F(2**28 - 99, 2**28) ** 1920 > F(999, 1000)
    print("affine ratio minimum in millionths", worst)


def _cylinder(total, least, largest):
    p = md.P
    acc = 0
    for n, k, mass in md.CYL:
        avg = min(largest, md.ceildiv(total - (128 - n) * least, n))
        acc += mass * avg**k * largest ** (31 - k)
    return F(md.ceildiv(acc, md.MASS * p**30), p)


def _extra(d):
    c4 = max(abs(x) for x in md.cosine(8 * d))
    c8 = max(abs(x) for x in md.cosine(16 * d))
    return _cylinder(32 * c4 + 48 * c8 + 48 * md.P, min(c4, c8), md.P)


def _uniform(d):
    a, b = md.norm([d]), md.norm([d, d])
    return _cylinder(32 * a + 96 * b, min(a, b), max(a, b))


def _bias(n):
    price = sum(
        F(x, md.P) * _extra(d) ** 3 * _uniform(d) ** n
        for d, x in enumerate(md.spectrum(1))
    )
    return price * F(2**32, _Q) ** (n * 128)


def _prefix():
    R = {8 * i + j for i in (2, 3, 10) for j in range(8)}
    k = sum(r - 1 in R for r in R)
    n = sum(all((t + j) % 128 not in R for j in range(16)) for t in range(126))
    assert (len(R), k, n) == (24, 22, 72) and comb(126, 31) <= 2**98
    return F(
        comb(n, 31)
        * sum(comb(k, j) * comb(126 - k, 31 - j) ** 2 for j in range(k + 1)),
        2 ** (294 + 4 + len(R) - k),
    )


def _capped_joint(e):
    paid = (
        *range(120, 140),
        *range(160, 230),
        *[i for i in range(230, 290) if i % 10 >= 4],
    )
    assert len(set(paid)) == 126
    remaining = []
    for j in (6, 9, 30):
        images = [i for i in range(300) if (3312 + 8 * i + j % 8) % 512 == j]
        assert len(images) == 5
        remaining.append([i for i in images if i not in paid])
    assert remaining == [[34, 98, 290], [35, 99, 291], [37, 101, 293]]
    center = 21000 + 6210 + 3 * 5490
    assert center == 43680
    assert F(224 * (2**28 - 99) * 344, _Q) > 4815
    lower = 3 * (28672 + 8280 + 4 * 4815 - center)
    upper = 3 * (2 * 28672 + 4 * 14336 - center)
    assert (lower, upper) == (37596, 213024)
    weight = F(5**61, 6**64 * 2**160)
    assert F(501, 500) ** 50 >= F(1105, 1000)
    assert F(1105, 1000) ** 10 >= F(271, 100)
    assert F(271, 100) ** 72 >= 2**103
    assert 50 * 10 * 72 == 36000 and weight * 2**206 >= 2**21
    hits = F(199, 200) * F(lower - 36000, upper - 36000)
    assert hits > F(89, 10000)
    assert F(1, 2**1490) + F(1, 2**147) <= F(1, 2**100)
    retained = F(925, 1000 * 2**52) * F(89, 10000) ** 2 - F(1, 2**100)
    assert retained > F(1, 2**66) > F(739, 1000 * 2**136)
    print("joint charge times 2^66, millionths >", retained * 2**66 * 10**6 // 1)
    assert e > F(925, 1000 * 2**52)


def _proof():
    from maskfloor import pack_test
    from productlayout import _check

    _check()
    pack_test()
    e = _prefix()
    _capped_joint(e)
    assert _bias(4) < F(320, 100)
    assert _bias(5) < F(229, 100)
    m = 224 * F(4300 - 320 - 229, 100) * (1 - F(1, _Q**2048))
    assert m > 8400
    lost = F(472, 100000) + F(3 * 256 * 32, 2**31) + F(3, _Q**256) + F(2**31, _Q) ** 256
    assert lost < F(1, 200)
    assert 3 * (28672 + 4815 + 8280) >= _Y0
    assert 8400 * 200 - 28672 >= 199 * 8280
    assert 3 * (2 * 28672 + 14336) == 215040
    hist = _histogram(3)
    _grid(hist, 3, _lower, 75, 600)
    _grid(hist, 3, _mixed, 81, 750)
    _grid(_histogram(1), 1, _four, 75, 260)
    mass = e * F(199, 200) * F(999, 1000) * F(1, 2**75)
    assert mass > F(18, 10 * 2**128)
    print("prefix scaled by 2^52, millionths", e * 2**52 * 10**6 // 1)
    print(
        "minimum clipped price scaled by 2^128, millionths >",
        mass * 2**128 * 10**6 // 1,
    )


if __name__ == "__main__":
    _proof()
