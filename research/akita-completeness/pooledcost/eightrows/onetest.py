from fractions import Fraction as F
from functools import cache
from math import ceil

from allowance import dot, norms
from groups import CELLS, moments
from hinge import density, earlier, eps, eta, ev
from tariffs import multiply


@cache
def inverse(i):
    w = moments("res", (i,))
    rows = [
        [w[r + k] for k in range(4)] + [F(int(r == k)) for k in range(4)]
        for r in range(4)
    ]
    for r in range(4):
        assert rows[r][r] > 0
        base = [x / rows[r][r] for x in rows[r]]
        for j in range(4):
            if j != r:
                rows[j] = [
                    x - rows[j][r] * y for x, y in zip(rows[j], base, strict=True)
                ]
        rows[r] = base
    return tuple(tuple(row[4:]) for row in rows)


def support(i, share):
    inv = inverse(i)

    def kernel(x):
        return tuple(ev(row, x) for row in inv)

    lo, hi = 0, 10**7
    while hi > lo + 1:
        mid = (lo + hi) // 2
        x = F(mid, 10**9)
        if share * ev(kernel(x), x) < 1:
            lo = mid
        else:
            hi = mid
    x = F(hi, 10**9)
    h = kernel(x)
    y = ev(h, x)
    dy = ev((h[1], 2 * h[2], 3 * h[3]), x)
    assert y > 0 and dy > 0 and h[3] >= 0
    t = x - y / (2 * dy)
    assert t > 0 and h[2] + h[3] * (t + 2 * x) >= 0
    return t, tuple(c / (2 * y * dy) for c in multiply(h, h))


@cache
def single(i, share):
    t, p = support(i, share)
    g, linked, e, link, full = norms(i)
    u = F(1, 512 * CELLS[i])
    vals = moments("res", (i,))
    fee = dot(p, vals) + e * u
    assert fee > 0
    b = tuple(abs(c) * u**j for j, c in enumerate(p))
    spectrum = ev(b, g) + full * u
    restricted = dot(b, linked) + link * u
    cost = earlier * density * fee
    response = cost + earlier * (eps * spectrum + 2 * eta * restricted)
    return t, cost, spectrum, restricted, response


def main():
    print(
        "class, threshold billionths, grid cost trillionths, full norm, restricted norm millionths, response cost trillionths"
    )
    for i in range(5):
        t, c, n, l, r = single(i, F(241, 10**6))
        print(
            i,
            ceil(t * 10**9),
            ceil(c * 10**12),
            ceil(n),
            ceil(l * 10**6),
            ceil(r * 10**12),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
