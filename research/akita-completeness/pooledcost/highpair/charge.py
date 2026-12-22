import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise, product
from math import ceil, comb, factorial
from pathlib import Path

from phases import parameters
from support import kind, r4, root, rs, up


def read():
    return [
        {i: [(F(q), F(t)) for q, t in v] for i, v in src.items()}
        for src in json.loads(Path("profiles.json").read_text())
    ]


def ev(points, q):
    m = next(i for i, (p, u) in enumerate(points) if p >= q)
    if m == 0:
        return F(0)
    x, y = points[m - 1]
    z, w = points[m]
    return y + (q - x) * (w - y) / (z - x)


def cross(x, y, lim=5000):
    grid = sorted({q for q, t in x + y})
    z = [(q, ev(x, q), ev(y, q)) for q in grid]
    slopes = []
    for q, u, v in z[1:]:
        if u == 0 or v == 0:
            return [(F(0), F(0)), (F(1), F(0))]
        t = rs(v / u).limit_denominator(lim)
        slopes.append((t, 1 / t))
    slopes = list(set(slopes))
    res = []
    for (p, u, v), (q, a, b) in pairwise(z):
        lines = [((s * u + t * v) / 2, (s * a + t * b) / 2) for s, t in slopes]
        candidates = {F(0), F(1)}
        for j, (l, r) in enumerate(lines):
            for m, n in lines[:j]:
                if (l - m) * (r - n) < 0:
                    k = (m - l) / (r - n + m - l)
                    c = l + (r - l) * k
                    if all(x + (y - x) * k >= c for x, y in lines):
                        candidates.add(k)
        for t in sorted(candidates):
            H = min(l + (r - l) * t for l, r in lines)
            j = (p + (q - p) * t, H)
            if res and res[-1] == j:
                continue
            if len(res) > 1:
                i1, i2 = res[-2:]
                if (i2[1] - i1[1]) * (j[0] - i2[0]) == (j[1] - i2[1]) * (i2[0] - i1[0]):
                    res.pop()
            res.append(j)
    return res


@cache
def layout(r):
    def label(i):
        return "D" if 12288 + 66 * 32 <= i < 12288 + 109 * 32 else kind(i)

    cells = "".join(label(r + 512 * k) for k in range(60))
    assert Counter(cells[:24:2]) == Counter(cells[1:24:2]) == Counter("LMH" * 4)
    assert Counter(
        "".join(sorted(t)) for t in zip(cells[:24:2], cells[1:24:2])
    ) == Counter(["LM", "HL", "HM"] * 4)
    return cells[24:]


layouts = Counter(layout(r) for r in range(512))
KMAX = {0: 4, 5: 14}
centers = sorted(
    list(range(0, 1401, 25))
    + [966]
    + list(range(1450, 2051, 50))
    + list(range(2100, 3201, 100))
)
P = F(246, 1000)
scale = 2**80
step = 2**12
resolution = 2**18


def constants():
    pmf = [F(0)] * 128
    rank = 2**98
    fixed = []
    for k in range(31, 0, -1):
        if rank == 0:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= rank)
        cnt = comb(n, k)
        for i in range(n):
            pmf[i] += F(comb(n - 1, k - 1), 2**98)
        for i in fixed:
            pmf[i] += F(cnt, 2**98)
        rank -= cnt
        fixed.append(n)
    assert rank == 0 and sum(pmf) == 31 and not pmf[127] and max(pmf) <= P
    assert max(62 - sum(pmf[i::4]) for i in range(4)) <= F(54408, 1000)
    delta = F(136, 1000)
    assert sum((p - F(31, 127)) ** 2 for p in pmf[:127]) <= delta**2
    r = F(comb(127, 31), 2**98)
    a, b, c, d = [F(comb(31, i), comb(127, i)) for i in range(1, 5)]
    v = a - b
    m = a - 3 * b + 2 * c
    u = a - 7 * b + 12 * c - 6 * d
    w = 3 * (b - 2 * c + d)
    assert m >= 0 and u <= 0
    alpha = r * v
    beta = max(3 * alpha**2, r * (w + 4 * delta * m + 6 * delta**2 * v + delta**4))
    print("p max, alpha, beta", float(max(pmf)), float(alpha), float(beta))
    return alpha, beta


@cache
def terms(first):
    chars = "LMH" if first else "EDTFBZ"
    U, R = read()
    out = {}
    for t in chars:
        out[t + "U"] = U[t]
        out[t + "R"] = R[t]
    for a, b in ["LM", "LH", "MH", "ED", "DT", "ET", "TB", "FB"]:
        if a in chars and b in chars:
            out[a + b] = cross(R[a], R[b])
    grid = sorted({v[0] for seq in out.values() for v in seq})
    rows = []
    for p, q in pairwise(grid):
        vals = {
            k: ceil((ev(points, q) - ev(points, p)) / (q - p))
            for k, points in out.items()
        }
        assert min(vals.values()) >= 0
        rows.append((q - p, vals))
    assert sum(p for p, d in rows) == 1
    return rows


@cache
def stems():
    result = []
    for p, v in terms(True):
        u = 4 * sum(v[t + "U"] for t in "LMH")
        a = 4 * sum(v[t + "R"] for t in "LMH")
        c = 4 * sum(v[t] for t in ("LM", "LH", "MH"))
        result.append((p, u, a, c))
    return result


@cache
def branches(S, m, n):
    left = S[::2]
    right = S[1::2]
    m = min(m, left.count("T"))
    n = min(n, right.count("T"))
    pp = Counter(t + w for t, w in zip(left, right))
    tt = min(m, n, pp["TT"])
    result = []
    for p, v in terms(False):

        def charge(chars, k, t, v=v):
            return sum(v[x + t] for x in chars if x != "T") + k * v["T" + t]

        a0 = charge(left, m, "R")
        a1 = charge(right, n, "R")
        u0 = charge(left, m, "U")
        u1 = charge(right, n, "U")
        c = tt * v["TR"]
        for h, cnt in pp.items():
            if "Z" in h or h == "TT":
                continue
            if h[0] == h[1]:
                c += cnt * v[h[0] + "R"]
            else:
                c += cnt * v[h if h in v else h[::-1]]
        result.append((p, u0, u1, a0, a1, c))
    return result


@cache
def table(h, n):
    t = ceil(scale / sum(h**i / factorial(i) for i in range(10)))
    out = [scale]
    for _ in range(n):
        out.append(up(out[-1] * t, scale))
    return out


def expn(n):
    a, b = divmod(min(n, 64 * resolution), step)
    coarse = table(F(step, resolution), 64 * resolution // step)
    fine = table(F(1, resolution), step)
    return up(coarse[a] * fine[b], scale)


def atoms(S, k0, k1, opts):
    c0, b0, w0 = parameters(k0, opts[0])
    c1, b1, w1 = parameters(k1, opts[1])
    shift = 224 * (b0 + b1)
    values = Counter()
    s1 = step * F(54408, 1000) / 10**7
    s2 = (step * P / 10**7) ** 2 * 832
    for (p, u, r, c), (q, u0, u1, a0, a1, h) in product(
        stems(), branches(S, KMAX[k0], KMAX[k1])
    ):
        mu = ceil((c0 * (u + u0) + c1 * (u + u1)) * s1 + step * shift)
        v = (c0 * (r + a0)) ** 2 + (c1 * (r + a1)) ** 2 + 2 * c0 * c1 * (c + h) ** 2
        sig = ceil(root(v * s2))
        values[mu, sig] += ceil(p * q * scale)
    assert sum(values.values()) >= scale
    return values, c0, c1, w0 + w1


def cost(V, t):
    total = 0
    for (mu, s), p in V.items():
        x = mu - t * step
        if x >= s:
            total += p * scale * (x**4 + 6 * x * x * s * s + 8 * x * s**3 + 9 * s**4)
        else:
            total += 24 * p * s**4 * expn(resolution * (s - x) // s)
    return F(total, step**4 * scale**2)


def scale_error(S, k0, k1, c0, c1):
    cells = table_u
    left = "LMH" * 4 + S[::2]
    right = "HLM" * 4 + S[1::2]
    v = sum((c0 * cells[x] + c1 * cells[y]) ** 2 for x, y in zip(left, right))
    v -= max(left.count("T") - KMAX[k0], 0) * (c0 * cells["T"]) ** 2
    v -= max(right.count("T") - KMAX[k1], 0) * (c1 * cells["T"]) ** 2
    return rs(rs(105) * 416 * v) / 10**7


def run(S, k0, k1, cs, opts=(None, None)):
    V, c0, c1, w = atoms(S, k0, k1, opts)
    t = scale_error(S, k0, k1, c0, c1)
    out = {}
    for center in cs:
        a = root(cost(V, center), 4, 10**9)
        u = root(
            a**4
            + 6 * alpha * a * a * t * t
            + 4 * rs(alpha * beta) * a * t**3
            + beta * t**4,
            4,
            10**9,
        )
        z = u + w
        out[center] = z
        if center == 900:
            print(
                "case",
                S,
                k0,
                k1,
                len(V),
                *[round(float(r), 3) for r in [t, a, u, w, z]],
                flush=True,
            )
    return out


def report(cs):
    data = {c: 0 for c in cs}
    for S, n in layouts.items():
        costs = [run(S, k0, k1, cs) for k0, k1 in product(KMAX, repeat=2)]
        for c in cs:
            x = max(row[c] for row in costs)
            data[c] += F(n, 512) * x**4
            if c in (900, 966):
                print("layout", c, S, n, ceil(10 * x))
    result = ["center,thousandth_upper,whole_upper"]
    for c, v in data.items():
        exact = r4(v)
        print("bound", c, float(exact), ceil(exact), flush=True)
        result.append(f"{c},{int(exact * 1000)},{ceil(exact)}")
    if cs == centers:
        Path("curve.csv").write_text("\n".join(result) + "\n")


def init():
    global alpha, beta, table_u
    alpha, beta = constants()
    table_u = {}
    for k, v in read()[0].items():
        fourth = sum(
            (q - p) * ((b - a) / (q - p)) ** 4 for (p, a), (q, b) in pairwise(v)
        )
        table_u[k] = ceil(r4(fourth)) if fourth else 0
    print("U norm", table_u)
    print("layouts:", layouts)
    print("rows:", len(stems()), len(terms(False)), flush=True)


if __name__ == "__main__":
    init()
    report(centers)
