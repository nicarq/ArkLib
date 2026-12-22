from rank import *

QUADS = (
    (9618240, 120274, 376),
    (5313800, 65200, 200),
    (1600176, 43158, 291),
    (1695001, 44112, 287),
)


def estimate(allowed):
    mu = F(85, 2) * 99 / Q
    v = F(1513, 4) * F(2**32, Q)
    second = v * allowed + 224**2 * mu**2
    costs = [ceil(SEL * 8 * (a + 224 * mu * b + second * c)) for a, b, c in QUADS]
    raw = sum(n * max(costs[j] for j in group) for group, n in LAYOUT.items())
    return raw, costs


def report(raw):
    k = 1 + 5 * (slack + H * raw)
    e = 162057981102
    b = S - F(15037, 25000) * (S + 7813954196) / 8
    d = F(200, 199) / GAP * (k * b + 5 * F(15037, 25000) * e / 8)
    return ceil(k * 10**9), ceil(d * 10**9)


if __name__ == "__main__":
    for i, (a, b, c) in enumerate(QUADS):
        assert (
            min(
                (a + b * x + c * x * x) * den - max(0, pi(i, x))
                for x in range(-4816, 9521)
            )
            >= 0
        )
    for j in [416, 800, 1000, 1200, 1400, 1440, 1500, 1600, 1650, 1670, 1680]:
        r, costs = estimate(j)
        print("pairs", j, r, *report(r), costs)
    for x in [173195882408, 182304389290, 176542972653, 70192451936, 50000000000]:
        print("raw", x, *report(x))
