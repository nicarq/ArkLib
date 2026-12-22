from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import pairwise, permutations, product
from math import comb, factorial, isqrt
from os import environ
from pathlib import Path

from conepack import B, F, directions, moment_int, verify
from guide import quotes, root
from phasegrid import QQ, SS, P, keys, lower_shape, upper_shape, weights
from quarter import BANDS, C, R, cap, feature

assert __debug__
K = keys(128)


def files():
    digest = sha256((root / "pooledcost/Statement.lean").read_bytes()).hexdigest()
    assert digest == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    print("statement", digest)
    for name in ["pairbands.json", "counts.json", "opposite.json"]:
        assert Path(name).read_bytes() == (Path(environ["CARRY"]) / name).read_bytes()
    assert BANDS[0][0] == 0 and BANDS[-1][1] > 430080
    assert all(x[1] == y[0] for x, y in pairwise(BANDS))
    assert all(len(w) == 32 for a, b, w in BANDS)
    guide, p = quotes()
    assert (
        -8
        * sum(
            (x[0] - 1) * a * b for x, a, b in zip(p, [80, 160, 32, 240], [5, 4, 5, 5])
        )
        >= -62_000_000_000
    )
    assert max(max(x) for x in guide) < 2 * 10**12
    print("original data and tariff verified")


def geometry():
    def tuples(a, b, c, d):
        return ((a, b + c, d, c - b), (a + b, c + d, d - c, b - a))

    def rot(x):
        a, b, c, d = x
        return b, c, d, -a

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    sides = 0
    for x in product(range(-8, 9), repeat=4):
        for i, r in enumerate(tuples(*x)):
            assert max(map(abs, r)) <= 16 and dot(r, r) <= [384, 512][i]
            assert abs(dot(r, rot(r))) <= 256
            sides += 1
    corners = set()
    for x in product((-8, 8), repeat=4):
        for r in tuples(*x):
            for _ in range(4):
                corners.add(r)
                r = rot(r)
    assert (384 + 512) * 16 == 14336 and 256 * 32 == 8192
    for k in K:
        assert cap(k) == 16 * sum(sorted(k)[-2:]) <= 128
        assert sum(weights(k).values()) == 384
    profiles = set()
    for k in K + [(u, v, v, u) for u, v in directions]:
        for x in set(permutations(k)):
            for signs in product([-1, 1], repeat=4):
                v = tuple(a * s for a, s in zip(x, signs))
                profiles.add(v)
    for v in profiles:
        k, g, z = feature(v)
        assert g == dot(v, v) and z == dot(v, rot(v)) and g * g >= 2 * z * z
        assert (
            max(abs(dot(v, c)) for c in corners)
            <= k
            == 16 * sum(sorted(map(abs, v))[-2:])
        )
    signs = Counter(
        sum(a * b for a, b in zip(s, rot(s))) for s in product([-1, 1], repeat=4)
    )
    assert signs == Counter({2: 8, -2: 8})
    print(
        "physical tuples",
        sides,
        "mode orientations",
        len(profiles),
        "patterns",
        dict(signs),
    )


def colex():
    verify()
    left = 2**98
    forced = []
    count = [0] * 128
    for k in range(31, 0, -1):
        if not left:
            break
        n = max(a for a in range(k, 129) if comb(a, k) <= left)
        for r in range(n):
            count[r] += comb(n - 1, k - 1)
        for r in forced:
            count[r] += comb(n, k)
        left -= comb(n, k)
        forced.append(n)
    assert left == 0 and sum(count) == 31 * 2**98 and count[127] == 0
    assert max(count) * 500 <= 123 * 2**98
    assert all(
        sum((2 - int((r + s) % 4 == 0)) * t for s, t in enumerate(count)) * 1000
        <= 54408 * 2**98
        for r in range(4)
    )
    for E, k in [(121, 16), (91234, 64), (440005, 160)]:
        for j, m in enumerate(moment_int(E, k), 1):
            a = F * E / 2
            b = F * (1 - 3 * F) * k * k * E / 24
            t = factorial(2 * j) * sum(
                a ** (j - 2 * i) * b**i / (factorial(j - 2 * i) * factorial(i))
                for i in range(j // 2 + 1)
            )
            assert t == Q(m, 500**j)
    print("colex layers", len(forced), "directional moments", B)
    for profile in SS:
        print("upper", profile, upper_shape(profile))
    for r in QQ:
        print("lower", r, lower_shape(r, 500), lower_shape(r, 600))


def digit(z):
    return ((z + 8) % 16) - 8


def carry(z):
    return digit((z - digit(z)) // 16) ** 2


def angular():
    for z in range(-14880, 14881):
        assert 16 * isqrt(carry(z)) - 8 <= abs(z) and carry(z) == carry(z % 256)
    for s in [-1, 1]:
        y = [carry(s * t) for t in range(129)]
        assert y == sorted(y)
    assert all(carry(t) >= carry(-t) for t in range(129))
    for i, (line, answer) in enumerate(
        zip(
            Path("witnesses.txt").read_text().splitlines(),
            Path("angles.log").read_text().splitlines(),
            strict=True,
        ),
        1,
    ):
        t, u, v, r, s, *w = map(int, line.split())
        h, j, l, m, n, base, err, _fee, _ix, *p = map(int, answer.split())
        assert (t, u, v, r, s) == (h, j, l, m, n)
        assert len(p) == 4 and sorted(p) == p and 0 <= p[0] <= p[3] <= 128
        assert (
            len(w) == 32 + len(K) and min(w[:32]) >= 0 and sum(map(abs, w)) <= 220 * P
        )
        assert err == 96 * sum(map(abs, w[32:])) + 90 * 10**7
        if t < 128:
            theta = [int(4 * j == t) for j in range(32)]
        else:
            a = t % 100
            b = t // 100 % 100
            c = t // 10000
            assert 0 < a <= b < 32 and 0 <= c <= 2
            theta = [(j - a + 2) ** c if a <= j <= b else 0 for j in range(32)]
        g = Q(
            sum(
                v * max(sum(carry(s * x) for x in p) - 8 * i, 0)
                for s in [-1, 1]
                for i, v in enumerate(theta)
            ),
            sum(theta),
        )
        cost = sum(
            a * max(carry(s * p[d]) + carry(s * p[3 - d]) - 4 * b, 0)
            for d in [0, 1]
            for s in [-1, 1]
            for b, a in enumerate(w[:32])
        )
        exact = 6 * (g * P - cost) * R**4
        for z, key in zip(w[32:], K):
            if z:
                a, b, c, e = p
                exact -= z * sum(
                    C[(a * f) & 255]
                    * C[(b * h) & 255]
                    * C[(c * j) & 255]
                    * C[(e * l) & 255]
                    for f, h, j, l in permutations(key)
                )
        assert abs(exact * 10**7 - base * R**4) <= (err + 1) * R**4
    print("angular certificates", i, "sorted points each", comb(132, 4))


if __name__ == "__main__":
    files()
    geometry()
    colex()
    angular()
