from fractions import Fraction as Q
from math import ceil, comb, log2
from pathlib import Path

import tiltedsource as t
from tiltedsource import COHORTS, POW, SCALE, up

assert __debug__
HERE = Path(__file__).resolve().parent
SINGLE = HERE / "single.txt"
UNIT = 10**9
LIM = {9: Q(4, 5), 10: Q(48, 25)}
TILT = Q(1, 1 << 136)
PRICE_FEE = Q(49, 100000) * TILT
BUDGET = Q(992, 1000) * TILT
OFFSET = {9: 778520110, 10: 1794691217}
THRESHOLD = 499200000000 - 432 * OFFSET[9] - 80 * OFFSET[10]
assert THRESHOLD == 19304015120


def price_check(p, f, price, low, delta, zero):
    assert 432 * LIM[9] + 80 * LIM[10] == Q(4992, 10)
    for n, normalizer in LIM.items():
        for structural, path in enumerate(
            [SINGLE, t.ROOT / "l3" / f"direct{n + 2}.txt"]
        ):
            prev = 0
            cutoff = ((54800, 53150), (59900, 58100))[n - 9][structural]
            for i, row in enumerate(path.read_text().splitlines()):
                e, b = map(int, row.split())
                assert e == 50 * i and prev <= b
                prev = b
                if e <= cutoff:
                    assert b <= OFFSET[n]
                if e <= 72000:
                    assert b <= 10266216726
                x = Q(b, UNIT) / normalizer
                if x <= f:
                    continue
                raw = e - 49 - delta * (n - 9) + zero * structural
                assert raw > 0 and x**p * POW <= price * low[raw]
            assert prev == 512 * UNIT
    assert 2 * (10266216726 - OFFSET[9]) < THRESHOLD
    for a in (p, 3 * p):
        y = Q(a * (2 * p - 1), 2 * p * (a - 1))
        assert y**a >= Q(4, 5) * (1 + 2 * p * (y - 1))


def lower(ps, p, f, cutoff, tiles):
    u = {}
    for k in ps:
        j = 3 * k % 512
        z = j // 8 if tiles else j
        u[z] = u.get(z, 0) + LIM[9 + (j < 80)]
    addresses = [(k - 171 * d) % 512 for k in ps for d in range(3)]
    assert len(set(addresses)) == len(addresses)
    weight = sum(u.values())
    q = sorted(a / weight for a in u.values())
    total = 1 - q[-1] - q[-2]
    for k in (2, 3):
        w = 1 - q[-1] if k == 2 else Q(1)
        h = q[-1] / (w - q[-1])
        gamma = 1 - h * (cutoff - 1)
        assert 0 < f < gamma < 1 and cutoff > 1
        value = w * gamma ** (p * (k - 1))
        for a in set(q):
            h = a / (w - a)
            for y in (cutoff, 1 + (1 - f) / h):
                value = min(value, k * a * (y * (1 - h * (y - 1)) ** (k - 1)) ** p)
        total *= value
    return weight / Q(4992, 10), Q(int(total * 10**9), 10**9)


def powers(step):
    low = [POW]
    high = [POW]
    for _ in range(320000):
        low.append(low[-1] * step.numerator // step.denominator)
        high.append(up(high[-1] * step.numerator, step.denominator))
    return low, high


def independent(high):
    def letter(w):
        return Q(sum(high[w * x * x] for x in range(-8, 8)), 16 * POW)

    return Q(ceil(POW * letter(1) ** 32 * letter(2) ** 96), POW)


def taylor(mom, cap, order, start, e, low, high):
    assert order % 2 == 0 and 0 <= start <= cap
    a = p = b = h = Q(1)
    for k in range(1, order + 1):
        p *= e / k
        a += p * mom[k] / SCALE
        h *= e * start / k
        b += h
    assert e * start < order + 1
    ratio = 1 + h * e * start / ((order + 1 - e * start) * b)
    layer = 0
    for left in range(start + 1, cap + 1, 16):
        right = min(left + 15, cap)
        w = min(SCALE, *(up(v, left**k) for k, v in t.even(mom).items()))
        layer += w * (high[right] - low[left - 1])
    return a * ratio + Q(layer, SCALE * POW)


def ground(late, e, al, exp, low, high, cuts):
    choices = [(108, 7300), (130, 10900), (122, 12500)]
    if late + e == 6:
        choices[1:] = [(124, 10800), (98, 11100)]
    if late + e == 4:
        choices = [(112, 7600), (94, 9200), (78, 9900)]
    out = Q(1)
    caps = []
    for k, (d, z) in enumerate(choices, 1):
        m = t.paired(k, late, e)
        cap = t.certify(m, cuts[k], 19040 * k)
        caps.append(cap)
        out += (
            comb(3, k)
            * taylor(m, cap, d, z, exp, low, high)
            * POW
            / low[k * (al - 9632)]
        )
    print(late, e, caps, "actual low", float(out))
    return out


def verify(weak):
    if weak:
        step, exp, p, f, d = (
            Q(10053, 10000),
            Q(52861, 10**7),
            32,
            Q(13, 40),
            Q(229, 200),
        )
        delta, zero, al, br, price = 5299, 1686, 10350, 37660, Q(1, 1 << 418)
        choices = [(2, 2)]
    else:
        step, exp, p, f, d = (
            Q(10061, 10000),
            Q(60815, 10**7),
            37,
            Q(69, 200),
            Q(113, 100),
        )
        delta, zero, al, br, price = 5320, 1690, 10360, 37970, Q(23, 20 << 481)
        choices = [(4, 4), (4, 2), (2, 4)]
    assert 1 + exp + exp**2 / 2 + exp**3 / 6 > step
    low, high = powers(step)
    price_check(p, f, price, low, delta, zero)
    assert price * low[al + br] >= POW * f**p
    items = [lower(range(a, b), p, f, d, True) for a, b in COHORTS]
    assert sum(w for w, _ in items) == 1
    factor = sum(w / b for w, b in items)
    print("degree", p, "F", [float(b) for _, b in items], "sum", float(factor))
    cuts = (0, 157, 161, 160 if weak else 165)
    fee = (
        sum(Q(sum(comb(b - a, k) for a, b in COHORTS), 1 << cuts[k]) for k in (1, 2, 3))
        + Q(1, 1 << 168)
        + PRICE_FEE
    )
    unit = (price * high[al + br] / POW) ** 3
    threshold = Q(4, 5) * (BUDGET - fee) / unit
    r = independent(high)
    ref = max(
        1 + r ** (n - 2 - z) * POW / low[br + delta * (n - 9) - 1024 - zero * z]
        for n in LIM
        for z in (0, 1)
    )
    print(
        "fee",
        float(fee / TILT),
        "remaining target",
        float(threshold),
        "residual reference",
        float(ref),
    )
    moment = max(ground(late, e, al, exp, low, high, cuts) for late, e in choices)
    print(
        "reference multiplier",
        float(threshold / factor / moment / ref**3),
        "bits",
        log2(float(threshold / factor / moment / ref**3)),
    )
    assert moment <= (50 if weak else 307)
    assert fee <= (Q(6760, 100000) if weak else Q(365, 100000)) * TILT
    j = Q(2823, 1000) if weak else Q(6509, 1000)
    h = 593377 if weak else 16669430910
    assert ref <= j and threshold >= h
    assert h > factor * j**3 * (50 * 200 if weak else 307 * 74000)


if __name__ == "__main__":
    verify(False)
    verify(True)
