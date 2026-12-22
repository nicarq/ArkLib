from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

from activity_price import activity
from endpoints import (
    CAP,
    FACTOR,
    HIGH,
    LIP,
    RANGE,
    SLOPES,
    D,
    coeff,
    combine,
    extras,
    fee,
    high,
    low,
    lowlist,
    middle,
    packet,
)
from guide import cv, json, quotes, root, tariff, up


def check_components():
    h = sha256((root / "pooledcost/Statement.lean").read_bytes()).hexdigest()
    assert h == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    assert HIGH == 14336 * 60 and RANGE[0] == 0 and RANGE[-1] == HIGH
    c, p, _ = json.loads(tariff.read_text())
    slope = Q(39, 8)
    assert SLOPES == (78,)
    assert 3 <= slope <= 8
    assert 62000000000 >= slope * sum(
        (r[0] - 1) * m * f for r, m, f in zip(p, cv.COPIES, cv.BANDS)
    )
    g = c[:2]
    for a in c[2:]:
        g.append(max(a, 2 * g[-1] - g[-2]))
    q = 2**32 - 99
    assert Q(g[-1] - g[-2], 50) * (Q(2**32, q) ** 4 + Q(9, 2 * q * q)) <= LIP
    assert all(a > 0 for a in packet())
    for h in RANGE:
        m, s = coeff(h)
        assert m >= 296 + Q(1286 * h, 10**6)
        assert s >= Q(189, 155) * (Q(112 * h, 100000) + 11)
        assert Q(CAP - m, s) in packet()
        assert fee(h) >= LIP * Q(27, 256) * (FACTOR * s) ** 4 / (CAP - m) ** 3
        assert high(h)[0] == (0, CAP)
    assert all((3 * (171 * j % 512)) % 512 == j for j in range(512))
    for mask in range(1, 256):
        A = tuple(z for z in range(8) if mask >> z & 1)
        for p in range(512):
            h, V = activity(A, p)
            assert V <= h <= HIGH
            cell = 0
            for b in range(30):
                for y in [p, p + 512]:
                    i = b * 1024 + y
                    if 12288 <= i < 29888:
                        r = (i - 12288) // 32 if i < 15808 else (i - 15808) // 128
                        if r != 109 and r % 8 not in A:
                            continue
                    if i >= 30536:
                        continue
                    cell += 224 if 30128 <= i < 30448 or 30464 <= i < 30528 else 14336
            assert h >= cell
    print("high endpoint and placement checks", 255 * 512)


def check_chord(g, p, j, s, r, t, q):
    m = cv.COPIES[j]

    def charge(z):
        a, b = divmod(z, 50)
        return (50 - b) * g[j // 2][a] + b * g[j // 2][a + 1]

    def price(e):
        y = m * (e + 1) - 1 + cv.BITS[j]

        def step(x):
            k = charge(x)
            return max(k, charge(x + 14336) - 50 * r * 14336) if t == D else k

        return up(sum(w * step(y + x) for w, x in q), 50 * 10**9)

    raw = [price(e) for e in range(0, 14337, 64)]

    def target(e):
        i, k = divmod(e, 64)
        unit = (64 - k) * raw[i] + k * raw[min(i + 1, len(raw) - 1)]
        return unit * 16 - s * m * (p[j][e] - 1) * 64

    return up(max(map(target, range(14337))), 1024)


def cases():
    pick = [
        (-1, 0, 360000, 78, 0),
        (7, 5, 860160, 78, 0),
        (62, 12, 470000, 78, 600),
        (65, 12, 600000, 78, 0),
        (64, 1, 0, 78, 0),
        (83, 12, 760000, 78, 20000),
    ]
    vals = {}
    for line in Path("endpoint.out").read_text().splitlines():
        (*a,) = map(int, line.split())
        if tuple(a[:5]) in pick:
            vals[tuple(a[:5])] = a[5:]
    assert len(vals) == len(pick)
    g, p = quotes()
    lo = dict(lowlist())
    extra = dict(extras())
    extra[0] = low(-3)
    for n, t, h, s, r in pick:
        q = combine(middle(), high(h), lo[n], *([extra[t]] if t < D else []))
        for j in range(4):
            assert vals[n, t, h, s, r][j] == check_chord(g, p, j, s, r, t, q)
    print("independent price checks", len(pick) * 4)


if __name__ == "__main__":
    assert __debug__
    check_components()
    cases()
