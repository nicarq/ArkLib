from fractions import Fraction
from math import log2

Q = 2**32 - 99


def digits(x):
    out = []
    for _ in range(11):
        v = (x + 4) % 8 - 4
        out.append(v)
        x = (x - v) // 8
    assert x == 0
    return out


def count(s, d):
    m = Q // 2
    h = 8**d
    n = 8 * h
    c = 4 * (n - 1) // 7
    aa = list(range(1, s + 1))
    cuts = {-m, m + 1}
    for a in aa:
        for j in range(-s, s + 1):
            b = -((m - j * Q) // a)
            if -m < b < m + 1:
                cuts.add(b)
    cuts = sorted(cuts)
    edges = 0
    for lo, hi in zip(cuts, cuts[1:]):
        shifts = [(a * lo + m) // Q * Q for a in aa]
        assert shifts == [(a * (hi - 1) + m) // Q * Q for a in aa]
        can = list(zip(aa, shifts))
        good = 0
        for x in range(lo, lo + n):
            for a, b in can:
                y = a * x - b
                if (y + c) % n >= n - a * h or (c - y) % n < a * h:
                    break
            else:
                good += 1
                if good <= 2 or x == lo + n - 1:
                    for a, b in can:
                        for sign in (-1, 1):
                            y = (a * x - b) * sign
                            assert -m <= y <= m and -m <= y + sign * a * h <= m
                            v = digits(y)
                            v[d] += a * sign
                            assert digits(y + sign * a * h) == v
        total = (hi - lo - h) // n
        assert total > 0
        edges += total * good
    return edges, Fraction(Q - edges, Q)


def coverage():
    for u in range(11):
        d, g = min((i % 11, i // 11) for i in range(8 * u, 8 * u + 8))
        assert d <= 3
        d4, g4 = min((i % 11, i // 11) for i in range(8 * u, 8 * u + 8) if i % 11 >= 2)
        assert 2 <= d4 <= 5
        print("slot", u, "s3", g, d, "s4", g4, d4)
    for s, levels, power in [(3, range(4), 77), (4, range(2, 6), 31)]:
        for d in levels:
            edges, p = count(s, d)
            prob = 8 * p**256
            print("s", s, "d", d, "edges", edges, "log2 cost", log2(float(prob)))
            assert prob < Fraction(1, 2**power)
    assert Fraction(3, 4) ** 256 * 8 < Fraction(1, 2**103)


def check_sweep():
    m = []
    for i in range(1024):
        a = i % 15
        v = [0] * 15
        v[a] = 1
        if a != 14:
            v[a + 1] = (-1) ** (i // 15)
        for j in range(0, 15, 5):
            assert abs(sum(128**k * v[j + k] for k in range(5))) < (Q - 1) // 2
        m.append(v)
    for r in range(68, 109):
        indices = sorted(set((256 * r + j - 16768) // 11 for j in range(15, 256)))
        rows = [m[i] for i in indices[:15]]
        rows.sort(key=lambda a: a.index(1))
        assert len(rows) == 15
        assert all(rows[t][t] == 1 and not any(rows[t][:t]) for t in range(15))
    print("rank 15 triangular example passed, all 41 rows")
    for k in range(1, 6):
        for r in range(3 * k, 201):
            assert 2 * (r - k + 1) - 2 >= r + k
    for k in range(1, 9):
        assert 15 - k + 1 >= k
    assert 3**8 - 1 < 2**13


if __name__ == "__main__":
    coverage()
    check_sweep()
