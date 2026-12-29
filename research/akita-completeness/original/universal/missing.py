from functools import cache
from math import log2

from frequency import (
    D,
    Q,
    T,
    bisect_right,
    bound,
    cap,
    distribution,
    envelope,
    p,
    prepare,
)

assert __debug__


def values(t, x):
    k = x // p.STEP
    l = x - k * p.STEP
    y, b, c = t[k]
    return y * p.STEP**2 + b * p.STEP * l + c * l * l


def single(mu, v):
    end = 14336 + p.CLIP
    d = end - mu
    base = d * d + v
    w = base << 384
    freq = [0] * (p.up(28672, 10) + 1)
    freq[p.up(mu * d - v, d * 10)] += d * d << 384
    freq[p.up(end, 10)] += v << 384
    for i, f in enumerate(p.even_cdf()):
        if i * 4 > p.CLIP:
            freq[p.up(end, 10)] -= base * f
            freq[p.up(14336 + i * 4, 10)] += base * f
    assert min(freq) >= 0 and sum(freq) == w
    return w, [(10 * i, x) for i, x in enumerate(freq) if x]


def missing(i, j):
    selected = set()
    for k in range(8):
        for b in i:
            selected.add(224 + 16 * k + b)
        for b in j:
            selected.add(416 + 2 * k + b)
    assert len(selected) == 8 * (len(i) + len(j))
    hist = {}
    for u in range(128):
        m = tuple(i for i in range(u, 512, 128) if i in selected)
        l = [0, 16, 80, 112][bisect_right([0, 16, 80, 112], u) - 1]
        key = (l, tuple(i // 128 for i in m))
        hist[key] = hist.get(key, 0) + 1
    return hist


groups = {}
for a_ in ((), (0,), (15,), (0, 15)):
    for d_ in ((), (0,), (1,), (0, 1)):
        groups.setdefault((len(a_), len(d_)), []).append(missing(a_, d_))


def get(a, A, B, v):
    mu = 10800
    d, law = distribution(mu, v)
    s, small = single(mu, v)
    assert s * s == d
    unit = p.STEP**2 * p.ONE
    base = 2**96

    @cache
    def cost(u, indices):
        cols = [
            (
                4 if 80 <= j < 240 else 5,
                (A if j < 240 else B) + (224 if 80 <= j < 272 else 0),
            )
            for j in range(u, 512, 128)
        ]
        fs = [p.spline(n, r, a, 8) for n, r in cols]

        def total(law, missing, offset):
            subset = [f for i, f in enumerate(fs) if (i in indices) == missing]
            out = 0
            for t, q in law:
                z = 1
                for f in subset:
                    z *= values(f, t + offset)
                out += q * (z * z if indices else z)
            return out

        x = total(law, False, 0)
        if not indices:
            return p.up(x * base, d * unit**4)
        y = total(small, True, 28672)
        return p.sqrt_up(p.up(x * y * base**2, s * d * unit**8))

    def charge(hist):
        out = 1
        for key, n in hist.items():
            out *= pow(cost(*key), n)
        return out

    limit = int(Q(39, 40) * 64 * a)
    return {
        z: max(
            0, limit - (p.up(max(charge(h) for h in hs), base**128) - 1).bit_length()
        )
        for z, hs in groups.items()
    }


def prices(A, B):
    data = []
    for v in (
        list(range(500, 2001, 100))
        + list(range(2250, 5501, 250))
        + list(range(6000, 10001, 500))
    ):
        p.CLIP = (
            6050
            if v < 650
            else 6000
            if v < 800
            else 5950
            if v < 1800
            else 5900
            if v < 3200
            else 5800
        )
        distribution.cache_clear()
        p.mix.cache_clear()
        choices = (
            [Q(7, 2), Q(13, 4), Q(3), Q(11, 4), Q(5, 2), Q(9, 4), Q(2)]
            if v <= 1700
            else [Q(3), Q(5, 2), Q(2), Q(3, 2)]
        )
        res = [get(a, A, B, v * 1000) for a in choices]
        best = {z: max(r[z] for r in res) for z in groups}
        data.append((1000 * v, best))
        print("V", v, best, flush=True)
    return data


def verify(A, B):
    floors = [[142, 116, 94], [117, 94, 77], [96, 77, 61]]

    data = prices(A, B)
    t = prepare()
    costs = [(z, envelope([(v, x[z]) for v, x in data])) for z in groups]
    high = [0] * len(costs)
    for s in range(311):
        for c in range(min(224, (620 - s) // 2) + 1):
            v = 346000 + p.up(49760 * bound(s, c), D)
            z = cap(t, s, c)
            for i, (_, price) in enumerate(costs):
                high[i] = max(high[i], p.up(T * price(v), z))
    for (z, _price), h in zip(costs, high):
        print(A, B, z, 200 - log2(h), flush=True)
        assert h * 2 ** floors[z[0]][z[1]] <= 2**200
    total = sum(
        Q(1, 2 ** (x + y + floors[i][j]))
        for i, x in enumerate([0, 26, 57])
        for j, y in enumerate([0, 33, 61])
    )
    assert total < Q(1, 2**141)
    R = Q(1001, 1000)
    S = Q(101, 100)
    epsilon = sum(Q(1, 2**b) for b in [3067, 201, 6000, 163, 151, 301])
    final = (
        R * (Q(1, 2**148) + Q(512, 2**160))
        + Q(39, 40) ** 4096
        + S * S * S * (R * total + Q(64, 2**151) + epsilon)
    )
    print("combined bits", -log2(final), flush=True)
    assert final < Q(1, 2**141)


if __name__ == "__main__":
    verify(5800, 700)
