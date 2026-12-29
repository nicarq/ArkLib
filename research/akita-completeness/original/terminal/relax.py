from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, gcd

from jointquad import power, root, spectrum
from law import exp

assert __debug__


def lower(h, b=42):
    smallest, next_smallest = sorted(h)[:2]
    t = smallest * next_smallest

    def level(s):
        return 100 * sum(i * i - t for i in s) - 2 * b * sum(
            i * j - t for i, j in combinations(s, 2)
        )

    loss = min(level(s) for i in range(5) for s in combinations(h, i))
    return 400 * (t - 1) + (464 * level(h) + 218 * loss) // 100


def small():
    q = 0
    for h in product(range(1, 7), repeat=4):
        if sum(h) > 9:
            continue
        k = lower(h)
        assert k >= 0, (k, h)
        x = power(k)
        for j in h:
            x *= spectrum(1)[j]
        q += x
    assert q < 2000
    print("four", float(q))


@cache
def amp(n, l=0, g=120):
    return sum(spectrum(n, l)[j] * power(g * (j * j - 1)) for j in range(1, 10))


def moments():
    m = amp(1) ** 2
    print("pair", float(m))
    q = 12 * amp(2, 0, 74) * amp(1, 0, 74) ** 2
    a = 16 * amp(3) * amp(1) + 12 * amp(2) ** 2 + 6 * 112 * F("21.25") * m
    print("mid", float(a), float(q))
    b = (
        (112 * F("21.25") + F(114**2, 4)) * m
        + 8 * amp(1, 2) * amp(1)
        + 4 * 114 * amp(1, 1) * amp(1)
        + 8 * amp(1, 1) ** 2
    )
    assert m < 30 and a < 441000 and q < 11200 and b < 185000
    print("mixed", float(b))


def proxy(p, q, r, z):
    p, q, r, z = map(F, (p, q, r, z))
    assert p >= 12 and q >= 15 and r >= 0 and z >= 0
    m = 353 + 30 * (p - 12)
    mixed = 4 * (9200000 + 185000 * (p - 12))
    fourth = F(8, 3) * (26250000 + 441000 * (p - 12) + 11200 * q * root(q) + 2000 * r)
    fourth = min(855**4, fourth)
    k = F("21.25")
    lo = 21 * 224
    near = max(0, 224 * (k - F("1.4")) - 2 * m)
    far = 224 * (k + F("1.4")) + 2 * m
    low = 8 * (22 * 112) ** 2
    t = low + fourth + 2 * mixed
    d = t - (lo + near) ** 2
    s = 22 * 224 + far + F("2.4") * 224

    def add(x):
        return 64 * x + 4 * 136 * root(x * s) + 4 * 3584 * s

    price = (
        2
        * (F(49, 16) * (1022 * add(d) + 2 * add(t)) + 1024 * F(3, 16) * add(t))
        / 10**12
    )
    R = (root(root(low)) + 16 * root(root(fourth))) / 256
    X4 = 3 * 224 * F("6.86") * 2816
    shift = F(17, 256) ** 2 * 57**2 * 1024
    c = (root(root(X4)) + root(root(64 * R**4))) ** 4
    e = (root(2816) + 8 * R) ** 2
    y = 2 * F("3.25") * 1024 * c / 10**12
    j = 8 * F("3.25") * e / 10**12
    base = root(price) + root(y) + root(j * shift)
    alpha = F(".000008")
    assert j < alpha
    diag = base**2 / (1 - j / alpha)
    w = max(F(0), far / 224 - F("25.81"))
    theta = w / 256
    extra = root(theta * F("6.5e-12") * 6 * 171**2 * 224 * 64 * 77)
    extra += max(0, F("2.76") * root(z) + F(".001") - F(".938"))
    high = 6 * extra**2
    tr = (
        F(896 * 64 * 13, 8 * 10**12)
        * 2
        * 15900000
        * (w + 2 * w / 16 + theta + 2 * root(F("6.86")) * theta / F(".68"))
    )
    print(
        "masks",
        p,
        q,
        r,
        z,
        "W",
        *[round(float(x), 3) for x in (diag, tr, high, diag + tr + high)],
    )
    return diag + tr + high


def fees():
    x = F("1.2") * F(".0058") / F(".08")
    y = (
        F("1.01") ** 2
        * exp(33 * x, True)
        * (1 / (1 - 8 * x) + 1 / exp(30 * (1 - 8 * x), False) / (1 - 10 * x))
    )
    print("d0", float(y))
    assert y < exp(60 * F(".0058") / F(".08"), False)
    for limit, s in zip(
        [72, 126, 201, 362, 644, 1351],
        [
            (12, 15, 400, ".1"),
            (24, 60, 5000, ".3"),
            (30, 100, 20000, ".7"),
            (40, 250, 50000, 1),
            (60, 400, 100000, 2),
            (100, 800, 200000, 5),
        ],
        strict=True,
    ):
        cost = proxy(*s)
        assert cost < limit
        print("total", float(F(".0058") * (76 + 92 + 60 - 192 + cost) + F(".005")))


a = 10**9
assert exp(F(".42"), True) * a < 1521961556
assert (exp(F(1), True) + 1 / exp(F(1), False)) * a < 2 * 1543080635
assert (exp(F(2), True) + 1 / exp(F(2), False)) * a < 2 * 3762195692


@cache
def transfer(seq):
    p, q, r, s = ([1] + [0] * 31, [0] * 32, [0] * 32, [1] + [0] * 31)
    assert seq.count(1) % 2 == 0
    for h in seq:
        u = 1521961556 if h == 1 else a
        m = 1543080635 if h == 1 else 3762195692
        for j in range(31, 0, -1):
            p[j], q[j] = p[j] + q[j], u * (a * p[j - 1] + m * q[j - 1])
            r[j], s[j] = r[j] + s[j], u * (a * r[j - 1] + m * s[j - 1])
        p[0] += q[0]
        r[0] += s[0]
        q[0] = s[0] = 0
    return [x + y for x, y in zip(p, s)]


def autocorrelation():
    goal = exp(F(".84") * 341 - F(119), False)
    for lag in range(1, 128):
        if lag == 64:
            continue
        g = gcd(lag, 128)
        z = [1] + [0] * 31
        for j in range(g):
            seq = tuple(1 + ((j + i * lag) % 64 >= 16) for i in range(128 // g))
            y = transfer(seq)
            z = [sum(z[i] * y[k - i] for i in range(k + 1)) for k in range(32)]
        assert F(z[31], 2**98 * a**62) ** 11 < goal
    assert 2 * 128 * 127 < exp(F(11), False)


def fsign():
    p = F(".33")
    x = F("1.06")
    norm = (2**98 * p**31 * (1 - p) ** 97) ** 11
    y = 1
    for d in [1, 2, 2, 2]:
        z = 0
        for h in product(range(-1, 2), repeat=4):
            n = sum(map(abs, h))
            z += (1 - p) ** (4 - n) * (p / 2) ** n / exp(x * d * sum(h) ** 2, False)
        y *= z
    assert y**88 * exp(F(127) + 100 * x, True) < norm
    assert 8 * 128**4 < exp(F(22), False)


def tests():
    c = 6 * F("1.75e-6") ** 2 * 171**2 * 128**2
    b = spectrum(1)
    tail = sum(
        x * y * power(70 * (min(i * i, 54) + min(j * j, 54)))
        for i, x in enumerate(b)
        if x
        for j, y in enumerate(b)
        if y and i + j >= 10
    )
    assert root(c) * amp(1) ** 2 < F("2.76")
    assert root(c) * 224 * tail < F(".001")
    assert F(".938") ** 2 < F(".88")
    assert (root(22) + 16 * root(F("25.81"))) / 256 < F(".34")
    assert (22 + 32 * F(".32") + 256 * F("25.81")) / 65536 < F(".34") ** 2
    assert F("21.25") * 2 * 10571 / 65536 < F("6.86")
    r = (root(root(8 * (22 * 112) ** 2)) + 16 * 855) / 256
    assert 8 * F("3.25") * (root(2816) + 8 * r) ** 2 / 10**12 < F(".000008")
    assert F(".248") * F(".02") + F(".0058") * (76 + 92 + 60 - 192) < F(".214")


def lower_failure():
    assert comb(126, 31) < 2**98
    row = {}
    for runs in range(1, 32):
        count = comb(30, runs - 1) * comb(96, runs)
        for j in range(32 - runs):
            i = 2 * j - (31 - runs)
            row[i] = row.get(i, 0) + count * comb(31 - runs, j) * 2**runs
    z = {0: 1}
    for _ in range(11):
        y = {}
        for i, x in z.items():
            for j, u in row.items():
                y[i + j] = y.get(i + j, 0) + x * u
        z = y
    assert sum(x for i, x in z.items() if i >= 83) * exp(F("47.4"), False) > 2 ** (
        11 * 129
    )


if __name__ == "__main__":
    autocorrelation()
    fsign()
    small()
    moments()
    tests()
    fees()
    lower_failure()
