from fractions import Fraction as F
from math import ceil

q = 4294967197
ii = 983270775
assert ii**2 % q == q - 1


def rank(mat):
    rows = {}
    for x in mat:
        x = list(x)
        for k in range(len(x)):
            if x[k] % q == 0:
                continue
            if k not in rows:
                r = pow(x[k], -1, q)
                rows[k] = [a * r % q for a in x]
                break
            x = [(u - x[k] * v) % q for u, v in zip(x, rows[k])]
    return len(rows)


base = [tuple(int(j == i) for j in range(4)) for i in range(4)]


def mul(x, y):
    p = [0] * 4
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            if i * j == 0:
                p[i + j] += a * b
            else:
                p[abs(i - j)] += a * b * (1 + (i == j))
                if i + j < 4:
                    p[i + j] += a * b
                if i + j > 4:
                    p[8 - i - j] -= a * b
    return tuple(v % q for v in p)


def add(x, y):
    return tuple((a + b) % q for a, b in zip(x, y))


def weights(xs):
    w = [base[0]]
    for x in xs:
        assert add(x, base[0]) != (0, 0, 0, 0)
        w += [mul(t, x) for t in w]
    return w


x = base[1]
assert rank([base[0], x, mul(x, x), mul(x, mul(x, x))]) == 4
assert rank(weights([x, base[2]])) == 4
K = weights([(i + 2, 1, i * i + 1, i**3 + 2) for i in range(8)])
A = weights([(i + 2, 0, 0, 0) for i in range(8)])


def rows(s, ww):
    out = {}
    for r in range(66, 109):
        row = [(0, 0, 0, 0)] * 11
        for h, w in enumerate(ww):
            i, u = divmod(256 * r + h - 16768, 11)
            assert 0 <= i < 1024
            if i in s:
                row[u] = add(row[u], w)
        out[r] = row
    return out


def omega(s):
    a = rows(s, A)
    hh = [
        rank([[z[0] for z in a[r]] for r in range(l, h)])
        for l, h in ((66, 96), (96, 109))
    ]
    k = rows(s, K)
    m = {r: [mul(v, b) for v in row for b in base] for r, row in k.items()}
    for t in (0, 2, 3):
        J = {64 * t + u for u in (12, 13, 26, *range(43, 53))}
        R = [r for r in k if not {2 * r, 2 * r + 1} & J]
        hh.extend(
            rank([[(v[j] + z * v[j + 1]) % q for v in m[r]] for r in R for j in (0, 2)])
            for z in (ii, -ii)
        )
    return hh


def check(s):
    B = [
        rank(
            [
                [int(128 * b + k in s) for b in range(8)] + [int(8 * k + r in s)]
                for k in range(59, 128)
            ]
        )
        for r in range(8)
    ]
    counts = [0] * 256
    complete = set()
    top = set()
    cc = [0] * 12
    for i in s:
        p = 16768 + 11 * i
        if p // 256 == (p + 10) // 256:
            complete.add(p // 256)
        n = {}
        for u in range(11):
            r, c = divmod(p + u, 256)
            counts[c] += 1
            b, j = divmod(3 * c, 64)
            if (8 * u) % 11 <= 2:
                top.add(b)
            if r < 109 and (32 if 6 <= b <= 9 else 0) <= j <= 62:
                n[r, b] = n.get((r, b), 0) + 1
                cc[b] = max(cc[b], n[r, b])
    assert (
        min(B) == 9
        and min(counts) >= 8
        and len(complete) == 45
        and len(top) == 12
        and min(cc) >= 8
    )
    om = omega(s)
    assert om == [11, 11] + [44] * 6
    print(
        "support, h, complete, top, response, signature, opening ranks",
        len(s),
        min(counts),
        len(complete),
        len(top),
        cc,
        min(B),
        om,
    )


def costs():
    for s in range(256, 4096):
        e = (s - 256) // 21
        assert (s - 256) // (e + 1) <= 20 and e < 256
        assert 3 ** (5117 - s) * 2**341 < q ** (256 - e)
    assert 2 ** (8192 + 5117 + 341) < q**512
    assert 2**341 < q**12
    d = 1024
    L = lambda d: q**128 * 16 ** (4095 + d) + 2 * q**64 * 256 ** (2047 + d)
    assert L(d) * 2**6000 < q**d
    assert L(0) ** 2 * 8 ** (256 * (88 - 64)) * 2**6000 < q**2048
    e14 = (
        F(1536, q)
        + 4 * F(q**127, 2 ** (3 * (5632 - 4095) - 512))
        + 8 * F(q**63, 2 ** (6 * (2816 - 2047) - 512))
    )
    e29 = (
        F(288, q)
        + 2 * F(2 * q**7, 2**256)
        + 2 * F(2 * q**10, 2**512)
        + 2 * F(q**32, 2 ** (256 * 12))
        + F(16, 2**256)
    )
    print("local 14-15 and 29 ppb", ceil(e14 * 10**9), ceil(e29 * 10**9))
    x = F(1000421, 10**6) * (19 * e14 + 20 * e29 + F(1, 2**60))
    print("transported extra image ppb", ceil(x * 10**9))
    assert x < F(8300, 10**9)


if __name__ == "__main__":
    for cuts in (4, 16, 24, 32):
        check(
            {
                i
                for i in range(1024)
                if i % 4 == 0 or ((i * i * 13 + i * 517 + 1) % 1031) < cuts * 16
            }
        )
    costs()


def subcube():
    global A, K
    sample = {
        i
        for i in range(1024)
        if i % 4 == 0 or ((i * i * 13 + i * 517 + 1) % 1031) < 384
    }
    slices = (0, 8, 32, 40)
    A = [v if h in slices else (0,) * 4 for h, v in enumerate(A)]
    K = [v if h in slices else (0,) * 4 for h, v in enumerate(K)]
    frozen = {i for i in range(0, 1024, 4)}
    frozen |= {(256 * r + h - 16768) // 11 for r in range(66, 109) for h in slices}
    for r in range(8):
        rows = []
        for k in range(59, 128):
            labels = [128 * b + k for b in range(8)] + [8 * k + r]
            row = [int(i in sample) for i in labels]
            if rank(rows + [row]) > len(rows):
                rows.append(row)
                frozen.update(labels)
        assert len(rows) == 9
    for b in range(12):
        for i in sorted(sample, key=lambda i: (i not in frozen, i)):
            ok = False
            for r in range(65, 109):
                if (
                    sum(
                        t // 256 == r
                        and (32 if 6 <= b <= 9 else 0) <= 3 * (t % 256) - 64 * b <= 62
                        for t in range(16768 + 11 * i, 16779 + 11 * i)
                    )
                    >= 8
                ):
                    ok = True
                    break
            if ok:
                break
        assert ok
        frozen.add(i)
    check(frozen & sample)
    check(sample | set(range(1024)) - frozen)
    print("superset free labels", 1024 - len(frozen))


if __name__ == "__main__":
    subcube()
