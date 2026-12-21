from fractions import Fraction as F
from itertools import product
from random import Random

SEED = 30710529
S = 512 * 10**9
G = S - F(3, 5) * 509958579976


def check(values, proxy, weights, v, x):
    a, b = F(3, 5) * v, F(37, 25000) * v
    enabled = a <= S - G / 100
    total = sum(weights)
    mu = F(sum(z * w for z, w in zip(proxy, weights, strict=True)), total)
    if mu >= a:
        return False
    p, err, var = F(0), F(0), F(0)
    for y, z, w in zip(values, proxy, weights, strict=True):
        valid = y is not None and enabled
        raw = min(S - a, max(0, y - a)) if valid else 0
        capped = min(S, y) if valid else 0
        assert raw == max(0, capped - a)
        p += w * raw
        err += w * max(capped - z, 0)
        var += w * (z - mu) ** 2
    excess = max(0, p / total - b)
    assert 4 * (a - mu) * (total * excess - err) <= var
    assert 10**9 * (a - mu) * (total * excess - err) <= 225199389 * var
    rate = 0 if x >= F(99, 100) else min(5, 1 / (1 - x))
    d = F(200, 199) / G * rate * excess
    assert 0 <= d * 10**9 <= 12374771870
    return True


def check_laws():
    exhaustive = 0
    v = 10**10
    for amounts in product((None, 0, v, S, S + 1), repeat=2):
        for costs in product((0, v // 4, v // 2, v, S), repeat=2):
            for w in range(11):
                exhaustive += check(amounts, costs, (w, 10 - w), v, F(4, 5))
    rng = Random(SEED)
    random = 0
    while random < 4000:
        n = rng.randrange(2, 10)
        w = [rng.randrange(1, 100) for _ in range(n)]
        v = rng.randrange(7726610880, 2 * S)
        y = [None if rng.randrange(6) == 0 else rng.randrange(3 * S) for _ in w]
        z = [rng.randrange(v) for _ in w]
        random += check(y, z, w, v, F(rng.randrange(-500, 1201), 1000))
    print(exhaustive, "valid grid laws and", random, "fresh weighted laws")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_laws()
