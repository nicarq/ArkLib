from fractions import Fraction as Q
from itertools import combinations
from math import comb

import obstruction as old
from certificate import P, cos_range, exp_up
from earlier import G, abs_hat

assert __debug__
LOW = 139
HIGH = 153
old.CAP = HIGH


def mask_prices():
    assert comb(126, 31) <= 2**98
    assert sum(old.D ** (i * i) for i in range(-126, 127)) < 13
    assert old.D**24 * 22 > 13 and 31 * (126 - 31) < 24 * 126
    seven, three = old.signed_sites(7), old.signed_sites(3)
    both = [sum(three[j] * three[i - j] for j in range(i + 1)) for i in range(HIGH + 1)]
    denom = 22**10 * 2 ** (129 * 13)
    return {
        s: Q(sum(seven[j] * both[s - j] for j in range(s + 1)), denom)
        for s in range(LOW, HIGH + 1, 2)
    }


def smoothing():
    v = [(i + 1) * (60 - i) for i in range(60)]
    cost = sum(x * x for x in v)
    f = [(((z + 8) // 16 + 8) % 16 - 8) ** 2 for z in range(256)]
    assert sum(f) == 256 * 43 // 2
    residual = Q(0)
    for h in range(1, len(v)):
        a = Q(sum(x * y for x, y in zip(v, v[h:])), cost)
        ll = Q(
            sum(x * cos_range(4 * h * (z + 128))[0] for z, x in enumerate(f)), 128 * P
        )
        hh = Q(
            sum(x * cos_range(4 * h * (z + 128))[1] for z, x in enumerate(f)), 128 * P
        )
        assert a > 0
        if h <= 3:
            assert ll > 0
            if h == 1:
                assert a > Q(998, 1000) and ll > Q(261, 10)
        else:
            residual += a * max(abs(ll), abs(hh))
            for u in range(1, 5):
                assert abs_hat([1] * 16, h * u) <= G ** (12 * u * u)
    assert residual < 16
    c, d = Q(6539, 10**6), Q(76, 10**6)
    for i in range(1, 13):
        centered = Q(sum(cos_range(2 * i * x)[0] for x in range(-15, 16, 2)), 16 * P)
        phase = Q(cos_range(2 * i)[0], P)
        assert min(centered, phase) > 0
        if i <= 4:
            assert centered >= Q(exp_up(-c * i * i), P)
            assert phase >= Q(exp_up(-d * i * i), P)
    w = [1 + int(i % 4 != 0) for i in range(128)]
    u = [1 + int(i % 64 >= 16) for i in range(128)]
    e2 = [1 if i % 64 < 16 else (4 if i < 64 else 0) for i in range(128)]
    for a in (u, e2):
        assert all(
            sum(x * a[(i - t) % 128] for i, x in enumerate(w)) == 392
            for t in range(128)
        )
    assert sum(w) == 224
    return c + d


def check():
    slopes = (0, 0, 2, 1, 2)
    for i, j, k in combinations(range(5), 3):
        assert (j - i) * (slopes[k] - slopes[i]) != (k - i) * (slopes[j] - slopes[i])
    u = [Q(v) - Q(i, 2) for i, v in enumerate(slopes)]
    assert max(u) - min(u) == Q(3, 2)
    assert (1 - Q(3, 4) + Q(3, 4) ** 2 / 3) / 4 == Q(7, 64)
    assert Q(7, 64) * Q(1, 2) * Q(5, 9) == Q(35, 1152)
    c = smoothing()
    prices = mask_prices()
    loss = Q(14336 * 3 * 128 * 99, 2**32)
    assert loss < Q(13, 100)
    assert 2 * sum(60 if (3 * p + 1) % 512 < 240 else 25 for p in range(512)) == 42400
    prob = Q(0)
    for s, p in prices.items():
        first = Q(224 * 261 * 998, 10 * 1000) * Q(P, exp_up(Q(7, 4) * c * s))
        rest = 224 * 16 * G ** (12 * s)
        rise = first - rest - loss
        hit = max(Q(0), (rise - 1028) / (9520 - 1028))
        prob += p * hit
        print(s, float(p * 2**130), float(rise), float(p * hit * 2**130))
    assert prob > Q(148, 100 * 2**131)
    assert prob * Q(5, 36) > Q(6, 2**136)
    assert prob * Q(35, 1152) > Q(14, 10 * 2**136)
    print("triple envelope x 2^136", float(prob * Q(35, 1152) * 2**136))
    print("grid x 2^131", float(prob * 2**131))
    print("pair envelope x 2^136", float(prob * Q(5, 36) * 2**136))


if __name__ == "__main__":
    check()
