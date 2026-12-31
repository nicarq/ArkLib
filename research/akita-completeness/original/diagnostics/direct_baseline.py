import sys
from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path

L3 = Path(__file__).resolve().parents[1] / "l3"
sys.path.insert(0, str(L3))
from certificate import CYL, MASS, P, cos_range, exp_up, up

assert __debug__
SCALE = 10**9
DUALS = {
    224: (
        (1033330053, 296837320, 768566493, 535297877),
        (0, 2330583, 47141460, 1533124536, 2813678929, 4891894402, 8702284881, 14692656155),
    ),
    448: (
        (1066262245, 307187412, 793394696, 552649674),
        (0, 2477682, 49652216, 1581133682, 2833097701, 5028235001, 8768854088, 14991009278),
    ),
    14560: (
        (5510400372, 2286583711, 4296141242, 3456507120),
        (0, 41733010, 570116834, 4970818480, 8000523561, 12469191543, 19419242562, 29675079284),
    ),
}


def _read_prices():
    rows = [tuple(map(int, line.split())) for line in (L3 / "direct12.txt").read_text().splitlines()]
    assert all(e == 50 * i for i, (e, _) in enumerate(rows))
    prices = [v for _, v in rows]
    assert 0 == prices[0] and prices == sorted(prices)
    return prices


def _high_tails():
    rho = Q(246, 1000)
    for t in range(32):
        count = sum(comb(n - t, k - t) for n, k, _, _ in CYL if k >= t)
        assert count <= MASS * rho**t
    tails = [Q(1), Q(1)]
    for t, tilt in enumerate((60, 84, 108, 131, 155, 178), 3):
        a = Q(tilt, 10000)
        excess = Q(exp_up(16 * a) + exp_up(-16 * a), 2 * P) - 1
        exponent = 30 * 56 * rho * excess - a * (256 * t - 136)
        tails.append(Q(2 * exp_up(exponent), P))
    assert all(0 <= x <= 1 for x in tails)
    return tails


def _guide(prices, extra):
    def cost(x):
        return prices[up(28672 + extra + x, 50)]

    def chord(x):
        i, r = divmod(x, 448)
        return (448 - r) * knots[i] + r * knots[min(i + 1, 128)]

    knots = [cost(448 * i + 50) for i in range(129)]
    for i in range(2, 129):
        knots[i] = max(knots[i], 2 * knots[i - 1] - knots[i - 2])
    assert knots[1] >= knots[0] >= 0
    assert all(a + c >= 2 * b for a, b, c in zip(knots, knots[1:], knots[2:]))
    domain = range(448 * 128 + 1)
    lift = max(0, max(cost(x) - chord(x) // 448 for x in domain))
    knots = [v + lift for v in knots]
    assert all(chord(x) >= 448 * cost(x) for x in domain)
    return knots


def _middle(y):
    return (y + 136) // 16 % 16 - 8


def _check_digits():
    for y in range(-2184, 1912):
        m = _middle(y)
        h = (y + 136) // 256
        assert y == (y + 8) % 16 - 8 + 16 * m + 256 * h
        assert abs(h) <= min(8, (abs(y) + 136) // 256)
        if abs(y) <= 16:
            assert abs(m) <= 1 and h == 0


def _price(knots, tails, b, c):
    assert len(b) == 4 and len(c) == 8 and min(*b, *c) >= 0
    intercept = 0
    for y in range(256):
        bounds = [cos_range(a * y, 256) for a in range(1, 5)] + [(0, 0)]
        lower = sum(w * (bounds[i + 1][0] - bounds[i][1]) for i, w in enumerate(b))
        for h in range(9):
            pair = sum(knots[_middle(v)**2 + h*h] for v in (y, -y))
            intercept = max(intercept, up(P * pair - 2 * lower, 2 * P) - sum(c[:h]))
    return intercept, ceil(intercept + sum(w * p for w, p in zip(c, tails, strict=True)))


def _shortfall_room():
    early = Q(1, 8192)
    later = 3 * (Q(145, 2) + early) + 8 + 20 + early
    for cap, floor in [(Q(40), 2603708), (Q(41), 1080657), (Q(125, 3), 61664), (Q(42), -452172)]:
        bill = (256 - 3 * early - later * cap / 40) / 4
        room = Q(992, 1000) * (bill - 2**136 * (1 - 1 / cap)**4096)
        assert room * 10**6 // 1 == floor
        print("cap, fresh shortfall room in millionths of 2^-136", cap, floor)


def _main():
    _shortfall_room()
    _check_digits()
    prices = _read_prices()
    tails = _high_tails()
    print("high tail ceilings in billionths", [ceil(p * SCALE) for p in tails])
    costs = {}
    for extra, (b, c) in DUALS.items():
        knots = _guide(prices, extra)
        intercept, value = _price(knots, tails, b, c)
        print("extra, intercept, cost in billionths", extra, intercept, value)
        costs[extra] = value
    raw = Q(452 * costs[224] + 30 * costs[448] + 30 * costs[14560], 512 * SCALE)
    assert raw <= Q(97, 100)
    assert raw + Q(47198061, 10**10) <= Q(39, 40)
    print("raw bound", raw, "saving at least 1/40")
    print("restricted words", 10 * 1024 * 128 + 10 * 4)


if __name__ == "__main__":
    _main()
