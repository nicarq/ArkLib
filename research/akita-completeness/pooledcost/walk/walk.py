from fractions import Fraction as F
from math import lcm, prod
from itertools import product
from degree import a, b, S, gamma, g
from survival import B


def test_event(V, xD, draw, randbelow, n):
    assert n >= 1
    V, xD = F(V), F(xD)
    if S - a * V <= b * V or xD >= F(99, 100):
        return False, 0
    r = gamma / g * min(5, 1 / (1 - xD))
    denom = lcm(B.denominator, 25000 * r.denominator)
    u = randbelow(int(denom * B))
    z = 0
    for j in range(1, n + 1):
        P = F(draw())
        assert 0 <= P <= S - a * V and (5 * P).denominator == 1
        step = denom * r * (P - b * V)
        assert step.denominator == 1
        z += int(step)
        if z <= u:
            return False, j
    return True, n


def parts(v):
    s = F(0)
    for x in v:
        s += x
        yield s


def lower(v):
    return max(min(parts(v)), F(0))


def check():
    for n in range(1, 8):
        for t in product([F(-3, 4), F(0), F(1, 3), F(1)], repeat=n):
            assert sum(lower(t[i:] + t[:i]) for i in range(n)) == max(sum(t), F(0))
    print("cyclic identity on all words over four prices, lengths 1 through 7")
    V = 425702768800
    xD = F(9, 10)
    C = S - a * V
    p = b * V / C
    r = gamma / g * 5
    rows = [(F(0), 1 - p), (C, p)]
    for n in range(1, 9):
        old = walk = work = F(0)
        for u in product(rows, repeat=n):
            v = [r * (x - b * V) for x, w in u]
            w = prod(w for x, w in u)
            old += w * max(sum(v), 0) / n
            walk += w * lower(v)
            work += w * (1 + sum(lower(v[:i]) / B for i in range(1, n)))
            for threshold in (0, B / 2, lower(v)):
                it = iter(u)
                con, j = test_event(
                    V, xD, lambda: next(it)[0], lambda m: int(threshold * m / B), n
                )
                assert con == (lower(v) > threshold)
                assert j == next(
                    (i + 1 for i, t in enumerate(parts(v)) if t <= threshold), n
                )
        assert old == walk
        print(
            n,
            "old upper mean, survival price, work",
            float(old),
            float(walk),
            float(work),
        )


if __name__ == "__main__":
    check()
