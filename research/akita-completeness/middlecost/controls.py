from book import (
    BETA,
    COSS,
    EXP,
    FACTOR,
    GRID,
    PROB,
    TRANS,
    UNIT,
    F,
    M,
    N,
    P,
    S,
    ceil,
    charge,
    comb,
    digit_phi,
    factorial,
    group,
    kernel,
    kernel_point,
    offered,
    phase,
    product,
    singles,
    slope,
    transform,
    up,
)


def kernel_check():
    sc = 10**55

    def exp_both(v):
        assert v <= 20
        if not v:
            return sc, sc
        a, b = 0, 0
        for k in range(32, -1, -1):
            a, b = (
                sc - up(b * v.numerator, v.denominator * 32 * (k + 1)),
                sc - a * v.numerator // (v.denominator * 32 * (k + 1)),
            )
        a -= up(sc * 5**33, 8**33 * factorial(33))
        for k in range(5):
            a, b = a * a // sc, up(b * b, sc)
        return a, b

    maxwidth = 0
    loads = range(1, 81)
    for load in loads:
        ranges = []
        for a, b in COSS:
            lower = exp_both(F(load * 49 * (GRID - a), 400 * GRID))[0]
            upper = exp_both(F(load * 49 * (GRID - b), 400 * GRID))[1]
            x, y = kernel_point(a, b, load)
            assert x * sc <= lower * EXP <= upper * EXP <= y * sc, (
                load,
                a,
                b,
                x,
                y,
                lower,
                upper,
            )
            maxwidth = max(maxwidth, y - x)
            ranges.append((lower, upper))
        for k, v in enumerate(kernel(load)):
            pairs = [
                COSS[(j * k) % 128][1] * (y if COSS[(j * k) % 128][1] > 0 else x)
                for j, (x, y) in enumerate(ranges)
            ]
            assert sum(pairs) * UNIT <= v * 128 * GRID * sc
    print(
        "Taylor enclosure for kernel loads, max width at 1e-28",
        len(loads),
        maxwidth,
        flush=True,
    )


def transforms_check():
    for k, d in enumerate(digit_phi()):
        assert all(d == digit_phi()[j] for j in {k, (-k) % 128})
        if k == 0:
            assert d == UNIT
            continue
        upper = 16 * GRID + 2 * sum(
            (16 - j) * COSS[k * j % 128][1] for j in range(1, 16)
        )
        assert upper * UNIT**2 <= (d + 1) ** 2 * 16**2 * GRID
    for low in (False, True):
        for parity in (0, 1):
            table = []
            for x in range(parity, 256, 2):
                lo = (x + 8) % 16 - 8
                mid = ((x - lo) // 16 + 8) % 16 - 8
                table.append(2 * lo**2 - 44 + 2 * parity if low else 2 * mid**2 - 43)
            for r in range(5):
                values = [v**r for v in table]
                for k in range(65):
                    a = transform(low)[k][r]
                    if not a:
                        if not k:
                            assert sum(values) == 0
                        elif not r:
                            assert max(values) == min(values)
                        elif low:
                            assert k % 16 and all(
                                values[i] == values[i % 8] for i in range(128)
                            )
                        else:
                            assert k % 16 == 0
                            assert all(
                                sum(values[t::8]) == sum(values[0::8])
                                for t in range(1, 8)
                            )
                        continue
                    z = 0
                    for offset in (0, 32):
                        combined = [0] * 128
                        for t, v in enumerate(values):
                            combined[(t * k - offset) % 128] += v
                        lo = sum(v * COSS[t][v < 0] for t, v in enumerate(combined))
                        hi = sum(v * COSS[t][v > 0] for t, v in enumerate(combined))
                        z += max(lo**2, hi**2)
                    denom = 128 * GRID * 2**r * factorial(r)
                    scale = 1 + (0 < k < 64)
                    assert z * (scale * UNIT) ** 2 <= a * a * denom**2
    print(
        "checked both parity grids, frequencies and collapsed multiplicities",
        flush=True,
    )


def group_check():
    for m, mx, h, p, low in [
        (1, 1, 1, 10, False),
        (4, 2, 1, 8, True),
        (4, 4, 2, 4, False),
        (3, 2, 1, 7, False),
    ]:
        load = mx * h * p
        z = phase(m, mx, h, p, 12, low, 1)
        for k in range(1, 65):
            if (k % 16 == 0) != low:
                continue
            a, b = singles(load, m)[k], singles(load, 2 * m)[k]
            assert z[k] ** (2 * load * m) * UNIT ** (
                12 * 124
            ) >= a**384 * b**1104 * UNIT ** (2 * load * m)
        for w in (1, 2):
            table = group(m, mx, h, p, 12, low, w)
            for j in range(mx + 1):
                f = transform(low)
                q = [F(x, UNIT) for x in f[0]]
                if j:
                    t = phase(m, mx, h, p, 12, low, j)
                    v = [F(sum(x * y for x, y in zip(t, r)), UNIT**2) for r in zip(*f)]
                else:
                    v = [0] * 5
                raw = [F(0)] * 5
                for e in product(range(5), repeat=4):
                    total = sum(e)
                    if total > 4:
                        continue
                    value = F(1)
                    for index, power in enumerate(e):
                        value *= (v if index < j else q)[power]
                    raw[total] += value
                assert all(
                    x * comb(4, j) * w**i * UNIT <= table[j][i]
                    for i, x in enumerate(raw)
                )
    print("group power control by direct four-position enumeration", flush=True)


def benchmark():
    rows = [
        (2, 0, False, 0, 6, 5843),
        (2, 0, False, 600, 6, 78525),
        (2, 0, True, 0, 6, 8479),
        (2, 0, True, 400, 6, 49769),
        (1, 0, False, 600, 4, 509),
        (1, 2, False, 0, 6, 73),
        (1, 2, False, 600, 8, 5161),
        (1, 2, True, 0, 8, 13),
        (1, 2, True, 400, 8, 695),
        (1, 2, True, 600, 8, 8726),
        (1, 2, True, 800, 10, 15495),
    ]
    for h, blow, proj, d, t, cost in rows:
        charged, qs = charge(12, h, d, F(t, 10), blow, proj, F(1, 2**100))
        assert charged == cost
        total = 0
        for i, q in enumerate(qs):
            pt = proj and i < 2
            x = slope(i, d, blow, pt)
            mu, b = offered(12, h, q, blow, pt)
            base = F(t, 10) - x * mu
            peak = q * base / (q - 1)
            bound = TRANS * (x * b / peak) ** q * (peak - base)
            total += N[i] * M[i] * P[i][-1] * BETA * bound
        assert ceil(PROB * FACTOR * (total + S * F(1, 2**100))) == cost
    print(
        "published response rows via the positive-part maximum", len(rows), flush=True
    )


if __name__ == "__main__":
    kernel_check()
    transforms_check()
    group_check()
    benchmark()
