from math import factorial
from itertools import combinations, permutations
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
from collections import Counter

BASE = Path(__file__).resolve().parents[2]
q = 2**32 - 99


def layout():
    def row(b, p):
        r, t = divmod(1024 * b + p - 15808, 128)
        assert 68 <= r <= 108
        g, d = divmod(t, 16)
        plane, h = divmod(d, 2)
        return r, 256 * g + 128 * h, plane

    def distinct(a):
        return len({r % 11 for r, x, d in a}) == len(a)

    blocks = range(24, 29)
    starts = set()
    for p in range(1024):
        a = [row(b, p) for b in blocks]
        assert distinct(a)
        starts.add(a[0][0])
    choices = Counter()
    sets = set()
    for j in range(512):
        pos = [171 * ((j - d) % 512) % 512 + 512 * h for d in (0, 1) for h in (0, 1)]
        assert len(set(pos)) == 4

        def indices(i, k):
            return [row(b, p) for b in (i, k) for p in pos]

        pairs = [(i, k) for i, k in combinations(blocks, 2) if distinct(indices(i, k))]
        assert pairs
        i, k = pairs[0]
        choices[i, k] += 1
        a = indices(i, k)
        assert all(x // 1024 == (x + 127) // 1024 for _, x, _ in a)
        assert len({(256 * r - 16768) % 11 for r, x, d in a}) == 8
        sets.add(tuple(sorted(r for r, x, d in a)))
        for b in (i, k):
            for p in pos:
                r, x, d = row(b, p)
                for n in (0, 1, 64, 127):
                    assert (15808 + 128 * r) * 128 + (
                        x // 256
                    ) * 2048 + d * 256 + x % 256 + n == (1024 * b + p) * 128 + n
    print("channels", 1024, "single starts", sorted(starts))
    print("first pairs", dict(choices), "sets", len(sets))
    print("all row sets", sorted(sets))
    for r in range(68, 109):
        labels = Counter((256 * r + j - 16768) // 11 for j in range(10, 256))
        assert sum(v == 11 for v in labels.values()) >= 21
        assert min(labels) >= 0 and max(labels) < 1024
    print("row condition automatic with at most 20 missing input labels")


def minor(a, b):
    out = [0] * 11
    for pi in permutations(range(3)):
        s = sum(a[i] * b[pi[i]] for i in range(3)) % 11
        swaps = sum(pi[i] > pi[j] for i in range(3) for j in range(i + 1, 3))
        out[s] += (-1) ** swaps
    return out


def determinant(mat):
    a = [r[:] for r in mat]
    c = 1
    for i in range(len(a)):
        for t in range(i, len(a)):
            if a[t][i]:
                if t != i:
                    a[t], a[i] = a[i], a[t]
                    c = -c
                break
        else:
            return 0
        u = a[i][i]
        c = c * u % q
        for t in range(i + 1, len(a)):
            factor = a[t][i] * pow(u, -1, q) % q
            a[t] = [(x - factor * y) % q for x, y in zip(a[t], a[i])]
    return c % q


def fourier():
    assert 6**10 < q
    checks = 0
    for a, b in combinations(range(1, 11), 2):
        for c, d in combinations(range(1, 11), 2):
            poly = minor([0, a, b], [0, c, d])
            mat = [
                [poly[(i - j) % 11] - poly[(10 - j) % 11] for j in range(10)]
                for i in range(10)
            ]
            assert determinant(mat) != 0
            checks += 1
    print("3x3 minor resultants over Fq after translation", checks)
    for k in range(1, 9):
        for a in combinations(range(11), k):
            p = set(a)
            for i, j in combinations(set(range(11)) - p, 2):
                assert {(r + i - j) % 11 for r in p} != p
        print(
            "support", k, "has", 11 - k, "unused phases and no nontrivial translation"
        )


def counts():
    layers = Counter()
    for u in range(11):
        a = [divmod(8 * u + t, 11) for t in range(8)]
        assert len({i for i, d in a}) <= 2
        layers.update(a)
    assert len(layers) == 88 and set(layers.values()) == {1}
    for c in (0, 1):
        for dig in range(-4, 4):
            b = (c - dig + 4) % 8 - 4
            c1 = (c - dig - b) // 8
            assert c1 in (0, 1) and b == -dig + c - 8 * c1
    for signed, k in ((False, 8), (True, 5)):
        a = Fraction(8 ** (6 * 11 - 24) * (2**24 if signed else 1), q**6) ** 256
        assert all(
            Fraction(8 ** (n * 11 - 24) * (2**24 if signed else 1), q**n) ** 256 <= a
            for n in range(3, 7)
        )
        tv = a * q ** (64 * k) / 2
        assert tv < 2**-512
        grid = Fraction(2**32, q) ** (128 * k)
        assert Fraction(251, 250) * grid < Fraction(201, 200)
        print(
            "signed",
            signed,
            "rows",
            k,
            "bias*2^",
            10752 if signed else 16896,
            float(a * 2 ** (10752 if signed else 16896)),
            "TV*2^512",
            float(tv * 2**512),
            "grid",
            float(grid),
        )
    assert Fraction(150 * (q - 819986333) ** 256, q**256) < Fraction(1, 2**71)


def source():
    assert (
        sha256((BASE / "pooledcost/Statement.lean").read_bytes()).hexdigest()
        == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    )
    data = (BASE / "moving/history.hpp").read_text()
    assert "digits(y,0,v,8,11,256);" in data
    assert "int j=16768+11*b+l;" in data
    assert "digits(td,0,T,16,8,256);" in data
    assert "assert(start==15808*128);" in data
    assert "store(S2,start,td);" in data
    print("source offsets and locked statement verified")


def digit_norm():
    for n, e, t in [(2**28, 18, 17), (q, 21, 19)]:
        assert sum((Fraction(e) ** i) / factorial(i) for i in range(48)) > Fraction(
            n, 6
        )
        assert 4 + Fraction(2, 3) * (1 + e) < t
    a = Fraction(8 ** (6 * 11 - 24) * 2**24, q**6) ** 256
    tv = a * (4 * 17 * 19) ** 1024 / 2
    assert tv < Fraction(1, 2**169)
    print("8 signed projected digit windows TV * 2^169", float(tv * 2**169))
    assert (2**32 - 1) // 15 * 15 == 2**32 - 1
    c = 8 * ((2**32 - 1) // 15)
    high = 7 * ((2**32 - 1) // 15)
    assert high - q + 1 + c == 99 and high + c == 2**32 - 1
    for x in (high - q + 1, -1, 0, 1, high):
        y = x
        for d in range(8):
            v = (y + 8) % 16 - 8
            assert ((x + c) // 16**d) % 16 == v + 8
            y = (y - v) // 16
        assert y == 0


if __name__ == "__main__":
    source()
    layout()
    fourier()
    counts()
    digit_norm()
