import occupancy
from m5 import earlier
from reserve import (
    UNIT,
    F,
    cache,
    charge,
    curve,
    grid,
    initialize,
    kernel,
    law,
    logup,
    net_price,
    p,
    ratios,
    row,
    setup,
    sh,
    steps,
    upper,
    verify,
)

assert __debug__


@cache
def oneprice(a):
    c = p.counts(1)
    r = F(1, 5)
    g = a**2 / 16
    x = [F(i - 96, 20) for i in range(len(c))]
    h = [r * t + g * t * t for t in x]
    assert min(h) > -1

    def bound(k):
        m = sum(w * p.exp2up(k * (1 + z)) for w, z in zip(c, h, strict=True))
        return (158 + 8 * logup(F(m, p.ONE << 512))) / k - 8

    b = min(bound(k) for k in range(1, 25))
    inv = [p.up(UNIT * p.exp2up(p.ceil(z) - z), p.ONE << p.ceil(z)) for z in h]
    return inv, b


def slide(y, z):
    return [
        p.up(max(v * w for v, w in zip(y[i : i + len(z)], z, strict=True)), UNIT)
        for i in range(len(y) - len(z) + 1)
    ]


@cache
def raw(a):
    end = (p.STOP + 31000 + p.STEP * 3) // 50 + len(p.counts(4)) + len(p.counts(1)) + 2
    x = [p.exp2up(F(v, p.UNIT) * a) for v in p.TABLE]
    x.extend([x[-1]] * max(0, end - len(x)))
    return slide(x, oneprice(a)[0])


@cache
def maxkernel(n, a):
    w = p.counts(n)
    x = raw(a)
    end = (p.STOP + 31000 + p.STEP * 3) // 50
    return [
        p.up(
            sum(v * b for v, b in zip(w, x[i : i + len(w)], strict=True)),
            1 << (n * 512),
        )
        for i in range(end + 1)
    ]


@cache
def overlay(n, a):
    if n < 30:
        return kernel(n, a)
    if n == 54:
        y = overlay(44, a)
        c = p.counts(1)
        return [
            p.up(sum(v * w for v, w in zip(y[i : i + len(c)], c, strict=True)), 2**512)
            for i in range(len(y) - len(c) + 1)
        ]
    assert n in (34, 35, 44, 45)
    return maxkernel(n - 31, a) if n < 40 else slide(maxkernel(n - 42, a), ratios())


def adjusted(a, N):
    def y(n, r, j=1):
        return charge(sh.price(n, r, a, F(7, j), N))

    def five(n):
        f = curve(n, a, N, False)
        return F(4, 5) * logup(
            sum(x * upper(F(5, 4) * f(16 * j)) for j, x in enumerate(law)) / 16**8
        )

    def four(n):
        return row(curve(n, a, N, True), 15) / 15

    z = {}
    for n in (5, 15):
        z[n] = 8 * (five(n + 30) - five(n))
        for r in (0, 224):
            z[n, r] = 8 * (max(y(n + 30, r), y(n + 30, r, 2) / 2) - y(n, r))
    for n in (4, 14):
        z[n] = four(n + 30) - four(n)
    for n in (5, 24):
        z[n, 1] = 8 * (y(n + 30, 224) - y(n, 224))
    diff = max(z.values()) + oneprice(a)[1] / 7
    v = net_price(a, N)
    print(
        "loss",
        a,
        N,
        round(float(diff), 2),
        max(z, key=z.get),
        [round(float(j), 2) for j in z.values()],
        flush=True,
    )
    return max(0, int(v - diff))


def start(v):
    setup(v)
    earlier.BUDGET[5] = (0, 0, 0, occupancy.LIMIT, 1000 * v)


def check(data):
    caps = [255, 224, 185, 151, 118, 85, 57, 33, 13]
    small = [303, 295, 283, 261, 228, 195, 159, 120, 85]
    tilts = {j for values in steps.values() for j in values}
    assert len(tilts) <= 18
    extra = F(105, 100) * (F(1, 2**160) + F(512 + len(tilts), 2**158))
    verify(data, 145, caps, small, extra)


if __name__ == "__main__":
    initialize()
    occupancy.verify()
    p.kernel = overlay
    check(grid(adjusted, start))
