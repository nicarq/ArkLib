from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path

import tiltedsource as low
import triad

assert __debug__
BASE = Path(__file__).resolve().parents[1]

q = 2**32 - 99
Q = q**4
rho = F(2**32, q)
theta = F(22, 39)
R = F(10061, 10000)
c = F(23, 20 << 481)
g = F(89, 500)
cap_rate = F(10027, 10000)
cap_g = F(21, 50)
units = F(4992, 10)
P = low.POW
u = (F(48, 25), F(4, 5), F(4, 5))
cap_u = (F(2773, 1000), F(156, 125), F(971, 3400))
normal = 56000
critical = F(640, Q)


def index(j):
    return int(j >= 80) + int(j >= 240)


def upper_root(a, b):
    y, z = 0, 2 * P
    while z - y > 1:
        m = (y + z) // 2
        if m**b * a.denominator >= a.numerator * P**b:
            z = m
        else:
            y = m
    assert F(z, P) ** b >= a
    return z


def grid():
    from critical import audit_geometry

    audit_geometry()
    T = 90
    scale = 1 << 768
    forward = upper_root(R, 45) * (scale // P)
    backward = upper_root(1 / R, 45) * (scale // P)

    def power(i):
        a = backward if i < 0 else forward
        b = scale
        i = abs(i)
        while i:
            if i & 1:
                b = low.up(b * a, scale)
            a = low.up(a * a, scale)
            i //= 2
        return b

    def bounds(center, weights, offset, factor):
        assert sum(weights) * 64 + offset == 3 * 14336
        n = len(weights)

        def one(k):
            v = power(k * (offset - 3 * center))
            for w in weights:
                v *= sum(power(k * w * d * d) for d in range(-8, 8))
            return low.up(v, 8**k * 16**n * scale**n)

        a = [one(k) for k in range(T + 1)]
        f = [scale] + [0] * T
        for _ in range(8):
            f = [
                low.up(sum(comb(k, j) * a[j] * f[k - j] for j in range(k + 1)), scale)
                for k in range(T + 1)
            ]
        assert f[0] == scale

        def moment(k):
            v = sum(
                comb(k, j) * theta**j * (1 - theta) ** (k - j) * f[j]
                for j in range(k + 1)
            )
            return factor * rho**n * v / scale

        return moment(45), moment(90)

    rows = [
        bounds(5320, [28] * 24, 0, factorial(6)),
        bounds(6125, [42] * 16, 0, factorial(4)),
        bounds(7690, [84] * 8, 0, factorial(2)),
        bounds(9305, [168] * 4, 0, 1),
        bounds(9305, [84, 168, 168, 168], 84 * 64, 1),
        (F(1), F(1)),
    ]
    constant = sum(power(3 * (cap - 9305)) for cap in [14336, 224] + [0] * 6)
    assert constant <= 8 * scale
    for x in range(-16, 17):
        for j in range(8):
            x, digit = divmod(x + 8, 16)
            assert abs(digit - 8) <= [8, 1, 0, 0, 0, 0, 0, 0][j]
        assert x == 0
    assert 1 - theta + theta * F(power(3 * (14336 - 5320)), scale) <= 23
    correction = 45 * 7**44 * 23 * F(49, Q)
    small = 1 + max(x for x, y in rows) + correction
    big = F(49 * 23, Q) / (7 - F(51, 10)) + max(y for x, y in rows) / F(51, 10) ** 90
    print("moments", [(float(x), float(y)) for x, y in rows])
    print("regular charge", float(small), "critical charge times Q", float(big * Q))
    assert small < F(55054992, 1000) <= normal
    assert big * Q < F(602879, 1000) <= critical * Q


def geometry():
    assert sum(u[index(i)] for i in range(240)) == theta * units
    triples = [
        (tuple(t for t in range(0, 16, 4) if t != 4 * j), F(1, 28)) for j in range(4)
    ]
    triples += [(tuple(range(4 * j + 1, 4 * j + 4)), F(6, 28)) for j in range(4)]
    assert sum(w for _, w in triples) == 1
    for t in range(16):
        assert sum(w * F(28, 3) for b, w in triples if t in b) == 1 + (t % 4 != 0)
    for i in range(240):
        assert (3072 + i) % 512 == i
        assert 224 * 64 == 14336
    assert 9 + 5 * 8 == 49
    d = F(1, 2**16)
    rank = 3 * d**10 + d**18 + d**16 + d**24 + (d + d * d) ** 16
    assert F(1, 2**318) + 104 * rho**144 * rank < F(1, 2**151)


def lower(weights, floor, m):
    assert sum(weights[index(j)] for j in range(512)) == units
    for a in (m, 3 * m):
        v = F(a * (2 * m - 1), 2 * m * (a - 1))
        assert v**a >= F(4, 5) * (1 + 2 * m * (v - 1))

    data = []
    for l, r in low.COHORTS:
        js = [3 * t % 512 for t in range(l, r)]
        assert len(
            {(171 * j - 171 * d) % 512 for j in js for d in range(3)}
        ) == 3 * len(js)
        w = sum(weights[index(j)] for j in js)
        a = sorted(weights[index(j)] / w for j in js)

        def bound(k, d, a=a):
            v = 1 - (a[-1] if k == 2 else 0)
            gamma = 1 - a[-1] / (v - a[-1]) * (d - 1)
            assert gamma >= floor
            z = v * gamma ** (m * (k - 1))
            for x in set(a):
                h = x / (v - x)
                for y in (d, 1 + (1 - floor) / h):
                    z = min(z, k * x * (y * (1 - h * (y - 1)) ** (k - 1)) ** m)
            return z

        best = max(
            (bound(2, F(i, 100)) * bound(3, F(i, 100)), i) for i in range(101, 161)
        )
        floor_scaled = int((1 - a[-1] - a[-2]) * best[0] * 10**9)
        assert floor_scaled > 0
        data.append((w / units, floor_scaled, best[1]))
    data_check = (
        [
            (590156529, 120),
            (761300026, 122),
            (738009716, 121),
            (770371683, 122),
            (797085660, 117),
        ]
        if m == 22
        else [
            (683720434, 125),
            (561743437, 135),
            (556175174, 135),
            (659740978, 138),
            (790544797, 123),
        ]
    )
    assert [(x, y) for _, x, y in data] == data_check
    print("class certificates (F times 10^9, d times 100)", data_check)
    assert sum(w for w, _, _ in data) == 1
    return F(5, 4) * sum(w * 10**9 / f for w, f, _ in data)


def column_check(caplo):
    for k, v in enumerate(u):
        i = int(k == 0)
        for e, path in enumerate(
            (BASE / "universal/single.txt", BASE / f"l3/direct{11 + i}.txt")
        ):
            m, prev = F(0), 0
            for t, row in enumerate(path.read_text().splitlines()):
                a, price = map(int, row.split())
                assert a == 50 * t and price >= prev
                prev = price
                j = max(a - 49, 0)
                x = F(price, 10**9) / v
                y = F(price, 10**9) / cap_u[k]
                j0 = j - 5320 * i + 1690 * e
                assert x**37 <= max(
                    g**22 * P / low.HIGH[14336],
                    c * (F(low.LOW[j0], P) if j0 >= 0 else F(P, low.HIGH[-j0])),
                )
                if y > cap_g:
                    m = max(m, y**17 * P / caplo[j])
            assert prev == 512 * 10**9
            yield k, e, m


def low_bound(exp, lo, hi):
    result = [F(1)] * 4
    for l, e in [(4, 4), (4, 2), (2, 4)]:
        params = [(108, 7300), (130, 10900), (122, 12500)]
        if l + e == 6:
            params[1:] = [(124, 12720), (98, 11100)]
        for k, (d, s) in enumerate(params, 1):
            M = low.paired(k, l, e)
            C = low.certify(M, low.CUT[k], 19040 * k)
            value = triad.taylor(M, C, d, s, exp, lo, hi)
            result[k] = max(result[k], value)
    print("real low multipliers", [float(x) for x in result])
    return result


def main():
    geometry()
    grid()
    a = lower(u, g, 22)
    b = lower(cap_u, cap_g, 17)
    caplo, caphi = triad.powers(cap_rate)
    h, h0 = triad.independent(low.HIGH), triad.independent(caphi)
    B, B0 = [], []
    for k, e, D in column_check(caplo):
        i, o = int(k == 0), int(k < 2)
        n = 7 + i - o - e
        B.append(
            c * h**n * F(low.HIGH[9632 + 1024 + 5320 * o - 5320 * i + 1690 * e], P)
        )
        B0.append(D * h0**n * F(caphi[9632 + 1024 + 14336 * o], P))
    expcap = F(26964, 10**7)
    for step, v in [(R, low.EXP), (cap_rate, expcap)]:
        assert 1 + v + v * v / 2 + v**3 / 6 >= step
    real = low_bound(low.EXP, low.LOW, low.HIGH)
    real_cap = low_bound(expcap, caplo, caphi)

    def reference(ground, floor, base):
        return sum(
            comb(3, k) * floor ** (3 - k) * max(base) ** k * ground[k] for k in range(4)
        )

    x = a * reference(real, g**22, B)
    y = b * reference(real_cap, cap_g**17, B0)
    z1, z2 = normal * x * 2**136, critical * y * 2**136
    fee = lowfee() + F(49, 100000)
    print("comparison", float(x * 2**136), float(y), "charges", float(z1), float(z2))
    print("fees", float(fee), "total", float(z1 + z2 + fee))
    assert z1 < F(212471, 1000000) and z2 < F(72853, 1000000)
    assert fee < F(3675, 1000000)
    assert F(17, 5) * (z1 + z2) + fee <= F(992, 1000)
    for a, b in zip(real[1:], [482, 231165, 111229648]):
        assert a < b
    for a, b in zip(real_cap[1:], [3252, 10567, 34331]):
        assert 1000 * a < b


def lowfee():
    return 2**136 * (
        F(1, 2**168)
        + F(1, 2**151)
        + sum(
            F(comb(r - l, k), 2 ** low.CUT[k])
            for l, r in low.COHORTS
            for k in (1, 2, 3)
        )
    )


if __name__ == "__main__":
    main()
