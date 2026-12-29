from collections import Counter
from fractions import Fraction as F
from math import ceil, comb

from cut12 import keep
from generaltrace import high
from halfpair import energy, images
from linearphase import (
    D,
    G,
    checkphase,
    early,
    lower,
    mass,
    middle,
    power,
    s,
    schur,
    up,
)
from pin4 import d_bad
from sharpfull import revised

assert __debug__

classes = [
    (4, 144, 144, 151),
    (3, 138, 32, 146),
    (2, 48, 48, 62),
    (4, 298, 176, 273),
    (3, 32, 32, 45),
    (4, 204, 96, 200),
    (3, 112, 112, 123),
]


def layout():
    groups = {}
    missed = set()
    for k in range(1024):
        if k < 512 and not keep(k):
            missed.add(k)
            continue
        R = tuple(
            r
            for r in range(12)
            if (64 * r + k // 16) % 3 == 0
            and (64 * r + k // 16) // 3 not in d_bad | set(range(129, 141))
        )
        if R == (0, 3, 6):
            R = (0, 3)
        Z = groups.setdefault(R, [0, 0])
        Z[0] += 1
        Z[1] += int(k < 192 or k >= 576)
    assert Counter((len(R), x, y) for R, (x, y) in groups.items()) == Counter(
        row[:3] for row in classes
    )
    assert sum(row[3] for row in classes) == 1000
    assert len(missed) == 48
    for r in range(24, 29):
        assert all(65 * 128 <= 1024 * r + k - 15808 < 110 * 128 for k in range(1024))
    assert 23 * 1024 + 576 == 65 * 128 + 15808 and 29 * 1024 + 192 == 110 * 128 + 15808
    for n in (97, 106):
        assert 2 * 128 * n * 22500 + 389270238 <= 10**9
        assert n * 687165 + 264 * 14336 + 384 * 224 <= 76800000


def envelope(t, n, N, m):
    t = F(ceil(t * 10**10), 10**10)
    rest = early.ex(t) - 1 - t - t * t / 2 - t**3 / 6
    w = [power(up(F(".9747")), j) for j in range(62 * (n + 1) + 1)]
    a = up(1 + t * t / 4 + rest)
    b = up(t + t**3 / 6)
    c = up(t * t / 4)
    z = [a + (b * y + c * power(y, 4) + D - 1) // D for y in w]
    extra = [power(x, m) for x in z]
    q = mass(1)
    total = sum(
        x * power(z[j], N - m) * sum(p * extra[i + j] for i, p in enumerate(q))
        for j, x in enumerate(mass(n))
    )
    return F(total, D**4)


def phase(r, K):
    ans = F(0)
    for n, N, m, x in classes:
        f = F(x, 1000)
        value = 0
        for i in range(161):
            t = K * G ** (310 - i) / (r * f * 1024)
            value += comb(160, i) * 123**i * 377 ** (160 - i) * envelope(t, n, N, m)
        ans += f * early.logup(max(1, value / 500**160))
    return ans * r


def low(w, r, z):
    p = F(8, 100)
    a = w - z
    p0 = F(1, 8)
    R = F(83, 100)
    marginal = z * F(
        revised(s * R / z, 2, 48, p0) + revised(s / (R * z), 3, 48, p0), 2000
    )
    t = s / (a * (1 - p))
    b = 976 * a * (p * lower(s / (a * p), 0) + (1 - p) * middle(t, 0, 155, False))
    phase_coef = (
        1024
        * a
        * (1 - p)
        * middle(t, 0, 155, True)
        / (F(3, 4) * G**310 + F(1, 4) * G**155)
    )
    out = phase(r, phase_coef)
    print("low", float(marginal), float(b), float(out), flush=True)
    return marginal + b + out + r * F(".07")


def main():
    layout()
    checkphase()
    fixed = s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496) - F("104.64")
    total = 0
    for a, b, c, d in [(52, 48, 24, 8), (40, 48, 16, 6)]:
        w, h, r, z = [F(j, 100) for j in (a, b, c, d)]
        u = 1 - w - h
        v = w + h - r
        assert 0 < r <= w - z and u in (0, F(".12"))
        val = 0
        for k, e in enumerate(energy(0), 1):
            cost = (
                high(e, w - r, h, 10**9)
                - s * F(294, 5) * (80300000 - 76800000) / 115000
            )
            expo = 0 if k == 1 else F("1.694") - k
            val += early.ex((cost / v + expo) / 4) ** 4
        result = fixed + F(".013") + schur.opening(s) + v * early.logup(max(1, val))
        if u:
            result += u * images(2 * s / u, 7)
        result += low(w, r, z)
        print("branch", a, float(result), flush=True)
        total += result / 2
    print("paired", float(total))
    assert total <= F("8.70")


if __name__ == "__main__":
    main()
