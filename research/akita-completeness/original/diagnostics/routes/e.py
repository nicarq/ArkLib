import sys
from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path

_L3 = Path(__file__).resolve().parents[2] / "l3"
sys.path.insert(0, str(_L3))
from certificate import CYL, MASS, P, cos_range, exp_up, up

assert __debug__
_CASES = (
    (11, 0, 70, (316397689, 29124595, 18561147, 606032419, 341925645, 15816605, 21223461, 88678727)),
    (12, 0, 70, (318886746, 29614943, 18836055, 609787091, 344056862, 16153137, 21095065, 89329240)),
    (12, 5000, 65, (665547043, 102955773, 61203610, 1073087428, 626957579, 58496166, 15256369, 155780588)),
    (12, 5500, 65, (714863360, 117208028, 67113751, 1131000640, 662578276, 66037238, 16475819, 161880069)),
)
_RHO = Q(246, 1000)


def _moments():
    for j in range(32):
        count = sum(comb(n - j, k - j) for n, k, _, _ in CYL if k >= j)
        assert count <= MASS * _RHO**j
    assert 25 * comb(126, 31) >= 22 * MASS
    for v in range(17):
        assert cos_range(v, 256)[0] >= exp_up(-v * v / (13000 * _RHO))
    for v in range(65):
        lo, hi = cos_range(v, 256)
        assert 0 <= lo and 4096 * (P - hi) >= v * v * P
    b = Q(31 * 2 * 14336, 126 * 4096)
    assert (3 * P + 22 * exp_up(-b)) * exp_up(Q(14336, 13000)) <= 25 * P**2


def _guide(count, offset):
    rows = [tuple(map(int, s.split())) for s in (_L3 / f"direct{count}.txt").read_text().splitlines()]
    assert all(e == 50 * i for i, (e, _) in enumerate(rows))
    table = [v for _, v in rows]
    assert table == sorted(table) and table[0] == 0
    assert table[up(86016 + offset + 50, 50)] < 512 * 10**9

    def cost(x):
        return table[up(28672 + offset + x, 50)]

    guide = [cost(224 * i + 50) for i in range(257)]
    for i in range(2, 257):
        guide[i] = max(guide[i], 2 * guide[i - 1] - guide[i - 2])
    assert guide[0] <= guide[1]
    lift = 0
    for x in range(57344):
        i, r = divmod(x, 224)
        lift = max(lift, cost(x) - ((224 - r) * guide[i] + r * guide[i + 1]) // 224)
    guide = [v + lift for v in guide]
    for x in range(57344):
        i, r = divmod(x, 224)
        assert (224 - r) * guide[i] + r * guide[i + 1] >= 224 * cost(x)
    assert guide[-1] >= cost(57344)
    return guide


def _high(tilt, active=30):
    t = Q(tilt, 10000)
    excess = Q(exp_up(16 * t) + exp_up(-16 * t), 2 * P) - 1
    bound = exp_up(active * 56 * _RHO * excess) - P
    for h in range(9):
        x = max(0, 256 * h - 136) * t
        lower = (P * P // exp_up(-x) + P * P // exp_up(x)) // 2
        yield P * (lower - P) // bound


def _middle(y):
    return ((y + 136) // 16 % 16 - 8) ** 2


def _intercept(guide, tilt, weights, active=30):
    a, b, c, d, e, f, g, j = weights
    assert min(weights) >= 0
    lower = [cos_range(i, 256)[0] for i in range(256)]
    upper = [cos_range(i, 256)[1] for i in range(256)]
    high = list(_high(tilt, active))
    intercept = 0
    for y in range(256):
        for z in range(y, 256):
            def marginal(i, table):
                return 2 * (table[i * y % 256] + table[i * z % 256])

            def mixed(i, k, table):
                return sum(table[(r * y + s * z) % 256] for r, s in
                           ((i, k), (i, -k), (k, i), (k, -i)))

            correction = (a * marginal(2, lower) - (a + d + f + g) * marginal(1, upper)
                          + c * marginal(4, lower) - (b + c) * marginal(3, upper)
                          + d * mixed(1, 1, lower) - e * mixed(1, 2, upper)
                          + f * mixed(1, 3, lower) + g * mixed(2, 2, lower))
            u = _middle(y) + _middle(z)
            v = _middle(-y) + _middle(-z)
            for h, q in enumerate(high):
                price = guide[u + 2 * h * h] + guide[v + 2 * h * h]
                intercept = max(intercept, up(2 * P * price - correction - 4 * j * q, 4 * P))
    return intercept, intercept + ceil(Q(d + f + g, 56)) + j


def _check():
    _moments()
    for y in range(-2184, 1912):
        h = (y + 136) // 256
        assert abs(h) <= min(8, (abs(y) + 136) // 256)
        assert y == (y + 8) % 16 - 8 + 16 * ((y + 136) // 16 % 16 - 8) + 256 * h
    expected = ((475858661, 478115273), (479247859, 481520543),
                (921662483, 926033181), (981019412, 985671591))
    for (count, offset, tilt, weights), limits in zip(_CASES, expected, strict=True):
        a, raw = _intercept(_guide(count, offset), tilt, weights)
        first = ceil(raw / (1 - Q(47198061, 10**10)))
        assert (raw, first) == limits
        print(count, offset, a, raw, first)


if __name__ == "__main__":
    _check()
