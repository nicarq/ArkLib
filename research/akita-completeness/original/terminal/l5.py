from collections import Counter
from math import comb, isqrt, log

from terminal import (
    F,
    Q,
    cache,
    ceil,
    density,
    explow,
    expup,
    factorial,
    image,
    mgf,
    mul,
    powup,
    product,
)

P = 10**12


@cache
def cosine(i):
    i %= 64
    if i == 0:
        return P, P
    if i == 16:
        return 0, 0
    if i > 32:
        return cosine(64 - i)
    if i > 16:
        l, h = cosine(32 - i)
        return -h, -l
    l, h = cosine(2 * i)
    return isqrt(P * (P + l) // 2), isqrt(P * (P + h) // 2) + 1


def fourier(t):
    X = 10**19
    assert 0 < t and t * 1024 < F(1, 4)
    v = [-(-expup(t * x * x) * X // Q) for x in range(-32, 32)]
    assert 4 * F(1, 4) ** 20 / factorial(20) < F(1, X)
    q = [F(1)]
    for h in range(1, 64):
        a = b = 0
        for x, w in zip(range(-32, 32), v):
            l, r = cosine(x * h)
            a += l * w - 2 * P
            b += r * w + 2 * P
        q.append(F(ceil(F(max(abs(a), abs(b)), sum(v) - 128)), P))
    return tuple(
        F(ceil(P * y), P)
        for y in [
            sum(q[0::2]),
            sum(q[1::2]),
            max(q[j] + q[j + 32] for j in range(0, 32, 2)),
            max(q[j] + q[j + 32] for j in range(1, 32, 2)),
        ]
    )


def fixedpow(a):
    return [powup(ceil(a * Q), n) for n in range(129)]


@cache
def constants(t, d):
    p0, p1, a0, a1 = fourier(2 * t)
    q0, q1, b0, b1 = fourier(t)
    assert q0 <= p0 and b0 <= a0 and 2 * q1 <= p1 and 2 * b1 <= a1
    assert a1 * p0 <= a0 * p1
    e = F(638, 1000)
    x = F(314, 6400)
    assert 32 * e * (x - x**3 / 6) > 1
    ep = fixedpow(e)
    p0s, p1s, a0s, a1s = map(fixedpow, [p0, p1, a0, a1])
    vals = [0] * 4
    eta = F(1, 5000)
    assert a0 <= 1 + eta
    base = ceil(Q * ((1 + eta) ** 48 - 48 * eta + 48 * eta**2))
    for r in range(1, 129):
        rh = 0
        m = 0
        for a in range(max(1, d - r), 129):
            while (
                m < min(a, r)
                and sum((d + (1 << i) - 1) >> i for i in range(m + 1)) <= a + r
            ):
                m += 1
            assert 1 <= m <= r
            k = r - m
            if k > 128 - a:
                continue
            f = product([a1s[k], p1s[r - k], a0s[128 - a - k], p0s[a + k - r], ep[a]])
            rh = max(rh, f)
        mass = sum(
            F(comb(32, j) * comb(96, r - j), 2**j) for j in range(min(32, r) + 1)
        )
        for n in range(1, 4):
            vals[n] += ceil(mass * mul(rh, powup(ep[max(1, d - r)], n - 1)))
    print("s,d,excess", float(t), d, *[round(v / Q, 8) for v in vals])
    return tuple(v + base for v in vals)


def donors(face=0, early=False, rows=False):
    if not face:
        cut = 6
        left = right = 0
        frozen = set(range(1286, 1289))
    else:
        cut = 241 if face == 5 else 244
        left, right = (
            {4: (98, 126), 5: (101, 122), 6: (97, 125)}
            if early
            else {4: (133, 238), 5: (129, 241), 6: (132, 244)}
        )[face]
        assert (face * 256 + left - 1108) % 7 == (face * 256 + right - 1108) % 7 == 0
        frozen = {face * 256 + j for j in range(left, cut)}
        if face in (4, 6):
            frozen.update(5 * 256 + j for j in [245, 246])
        if face == 6:
            frozen.update(4 * 256 + j for j in [241, 242, 243])
        if face == 5:
            frozen.update(4 * 256 + j for j in [241, 242, 243])
            frozen.update(6 * 256 + j for j in [241, 242])
    count = Counter()
    exceptions = set()
    for j in range(256):
        cells = []
        for r in [4, 5, 6]:
            i = r * 256 + j
            if not 1108 <= i < 1780 or i in frozen:
                continue
            k = (i - 1108) % 7
            if k == 6:
                continue
            assert not (face == r and left <= j < cut)
            if (i + 6 - k - cut) % 256 < (j - cut) % 256:
                exceptions.add(i + 6 - k)
            cells.append(i)
        assert cells, (face, j)
        count[tuple(i // 256 - 4 for i in cells) if rows else len(cells)] += 1
    cost = F(1)
    for i in sorted(exceptions):
        n = 0
        while i - 1 - n in frozen and n < 6:
            n += 1
        assert n >= 1, (face, i)
        assert not (i in range(face * 256 + left, face * 256 + right))
        cost *= (1 + F(1, 4 * 32**n)) ** 128
    if face:
        assert 1108 <= face * 256 + left < face * 256 + right <= 1780
        assert all((j - cut) % 256 >= (left - cut) % 256 for j in range(left, right))
    assert sum(count.values()) == 256
    return count, cost


def check(st, d, face=0, early=False, price=40, op=8, H=47009140, margin="0"):
    s = F(st, 10**6)
    h = F(3, 25)
    t = s * (1 + (1 + 1 / h) / 4096)
    carry = 2 * (1 + h) * 776026197 / 4096
    ct, cost = donors(face, early)
    cc = constants(t, d)
    factors = [
        price * Q,
        ceil(cost * Q),
        powup(ceil(Q * density), 128 * (96 + 56 + op)),
    ]
    for a, n in ct.items():
        factors.append(powup(cc[a], n))
    for w, c in [(1, 32), (2, 96)]:
        factors.append(powup(mgf(w * t, range(-32, 32)), 256 * c))
        factors.append(powup(image(w * s), (56 + op) * c))
    lhs = product(factors)
    rhs = explow(s * (H - carry) - 96)
    assert lhs < explow(s * (H - carry) - 96 - F(margin))
    slack = log(rhs) - log(lhs)
    print("face", face, early, dict(ct), "slack", round(slack, 6))
    return slack


if __name__ == "__main__":
    assert __debug__
    for s, d, H in [
        (72, 16, 43806000),
        (80, 18, 43700000),
        (82, 20, 43633000),
        (90, 22, 43593000),
    ]:
        check(s, d, op=0, H=H)
    for s, d, main, fallback in [
        (80, 20, ["15.54", "15.40", "15.12"], ["14.14", "14.28", "13.72"]),
        (86, 20, ["14.43", "14.22", "13.80"], ["12.31", "12.52", "11.67"]),
        (90, 22, ["21.44", "21.31", "21.05"], ["20.14", "20.27", "19.75"]),
    ]:
        for face in (4, 5, 6):
            check(s, d, face, False, margin=main[face - 4])
            check(s, d, face, True, margin=fallback[face - 4])
    assert explow(96) > Q * 2**138
