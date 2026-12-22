import random
from collections import Counter
from itertools import product

from span import count, deg, dist, gcd, layers


def readout(i):
    j, k = divmod(i, 16)
    if j == 0:
        return 1 << (4 * k)
    if j == 4:
        return 1 << (4 * k + 64)
    if j > 4:
        j = 8 - j
    return (1 << (4 * k + j)) ^ (1 << (4 * k + 64 + 4 - j))


def lanes(r):
    out = [0] * 16
    while r:
        a = r & -r
        t, j = divmod(a.bit_length() - 1, 16)
        out[j] |= 1 << t
        r -= a
    return out


def profile_key(rows):
    g, v = 0, -1
    for y in rows:
        g = gcd(g, y)
        v = max(v, deg(y))
    return g, v


def rank(rows, mask):
    basis = {}
    for y in rows:
        if not y:
            continue
        for k in range(16):
            x = (y << k) & mask
            while x:
                d = x.bit_length()
                if d not in basis:
                    basis[d] = x
                    break
                x ^= basis[d]
    return len(basis)


def direct(n):
    loc = dist()
    for r in range(n + 1):
        state = Counter()
        vals = [readout(i) for i in range(128)]
        for sig in product(vals, repeat=r):
            t = 0
            for a in sig:
                t ^= a
            state[profile_key(lanes(t))] += 1
        assert state == Counter({u: y[r] for u, y in loc.items()})
    print("ordered packing checks", sum(128**r for r in range(n + 1)))


def sample():
    rng = random.Random(24398)
    for i in range(4000):
        bits = 0
        for _ in range(rng.randrange(1, 16)):
            bits ^= readout(rng.randrange(128))
        if not bits:
            continue
        vals = lanes(bits)
        g, v = profile_key(vals)
        u, d = deg(g & -g), deg(g)
        assert rank(vals, 2**23 - 1) == 16 + v - d
        n, _ = rng.choice(list(layers()))
        s = 8 * rng.randrange(16)
        y = sum(1 << j for j in range(23) if (s + j - 15) % 128 < n)
        lo = max(
            count(n, (s + v) % 128, 16 + v - u) - (d - u),
            *(count(n, (s + j) % 128, 16) for j in (u, v)),
        )
        assert rank(vals, y) >= lo
    print("sampled binary elimination checks", 4000)


if __name__ == "__main__":
    assert __debug__
    direct(3)
    sample()
