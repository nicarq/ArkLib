from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from oneoutside import table
from spanrun import geometry

assert __debug__
q = 2**32 - 99
eta = F(2**32, q)
geometries = range(4, 24)


def origin(j, i, c):
    t = 4 + 8 * (7 + j // 4) + i
    return 256 * t + c - 16768


def sections(j):
    cols = [(64 * (j % 4 + 1) + a) % 256 for a in range(192)]
    s = next((i for i, c in enumerate(cols) if i and not c), 192)
    return cols[:s], cols[s:]


def check_wrap(j):
    row = 23 + j // 4
    first, second = sections(j)
    _, prior = table(row, first, set())
    new, _ = table(row, second, prior)
    assert len(new) <= len(second)
    for c in range(len(second)):
        assert not c or sum(a == c for _, a, _ in new) <= 1
        f = sum(b < c for _, a, b in new)
        live = [i for i, a, b in new if a <= c <= b]
        assert f <= c and len(live) <= c - f + 2
        if f + len(live) // 2 <= c:
            continue
        assert len(live) == 2
        phases = sorted(origin(j, i, c) % 11 for i in live)
        assert phases[0] == 0
        assert any((8 * phases[1] + s) % 11 == 10 for s in range(8))
        if c:
            assert row == 28 and c == 1 and sorted(live) == [0, 4]
            assert origin(j, 0, 0) % 11 == 10 and origin(j, 4, 0) % 11 == 0


def check_first(j):
    row = 23 + j // 4
    first, _ = sections(j)
    assert len(first) >= 64
    base, _ = table(row, first, set())
    assert all(sum(a == i for _, a, _ in base) <= 1 for i in range(1, len(first)))
    assert all(sum(b == i for _, _, b in base) <= 1 for i in range(len(first) - 1))
    sections_with_gap = [
        i for i in range(11) if not any(a in (i + 1, i + 4) for _, a, _ in base)
    ]
    assert sections_with_gap
    start = sections_with_gap[0]
    for k in range(1, 55):
        entries, _ = table(row, first[start : start + k], set())
        m = len(entries)
        assert {i for i, _, _ in entries} == set(range(9))
        assert max(sum(i == a for a, _, _ in entries) for i in range(9)) <= 6
        if m < k + 1:
            return
        for v in range(min(4, k - 1) + 1):
            max_rank = m - 9 + v
            assert max_rank <= k + 1
            if max_rank >= k + 1:
                assert (v == 3 and k == 4 and max_rank <= 5) or (
                    v == 4 and k <= 12 and max_rank <= 13
                )
        if m == k + 1:
            return
    raise AssertionError


def word_cost():
    m = 65536
    scale = 10**8
    degree = 6000 * 15 // 2
    assert 2 * degree**2 < q
    total = 0
    for i in range(m // 2):
        x = F(2 * i + 1, 2 * m)
        u = F(355, 113) * min(16 * x % 1, 1 - 16 * x % 1)
        v = F(333, 106) * x
        upper = u - u**3 / 6 + u**5 / 120
        lower = v - v**3 / 6 + v**5 / 120 - v**7 / 5040
        h = upper / (16 * lower) + F(24, m)
        total += 1 + isqrt(int((h**2 + F(1, 6000)) * scale**2))
    mean = F(2 * total * (q // m + 1), q * scale)
    cost = eta * mean**8 + F(99, q)
    assert cost**5 < F(1, 2**114)
    for v, p in [(6, 5), (7, 13)]:
        assert 114 * 256 * (64 - p) >= 5 * (32 * (1024 * (16 - v) + 64) + 500)
    print("one-word upper", float(cost))


def run_tables():
    scans = [geometry(23 + j // 4, j % 4, r) for j in geometries for r in range(2)]
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "alllow")
        run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                exe,
            ],
            check=True,
        )
        out = run(
            [exe],
            input=" ".join(
                map(str, [len(scans), *(v for scan in scans for v in scan)])
            ),
            text=True,
            capture_output=True,
            check=True,
        )
    rows = [[int(v) for v in s.split()] for s in out.stdout.splitlines()]
    assert len(rows) == 1200 and all(len(row) == 65 for row in rows)
    return rows


@cache
def candidates(j, t, e, axis, h):
    mode = 2 if e == 2 else int(e == 1 and not axis)
    a = 60 * (j - 4) + mode * 10 + t - axis
    prices = list(map(min, runs[a], runs[a + 30]))
    values = set()
    for r in range(min(4, t - axis) + 1):
        for z in range(min(2, max(0, r - 1)) + 1):
            for d in range(4 * h, 65):
                for k in range(max(0, d - axis - t - z, 4 * h - t - z), prices[d] + 1):
                    values.add((r, z, k))
    return values


def remaining():
    left = set()
    for x, y, e, f, g in product(
        range(1, 10), range(1, 10), range(3), range(2), range(2)
    ):
        h = x + y - e
        if min(x, y) < e or h > 16 or (e == 2 and not f * g) or max(x - f, y - g) > 8:
            continue
        for j in geometries:
            for (r, z, k), (s, w, l) in product(
                candidates(j, x, e, f, h), candidates(j, y, e, g, h)
            ):
                if (
                    k != l
                    or min(r + e - x, s + e - y) > 0
                    or max(z, w) == 0
                    or min(z, w) >= 2
                ):
                    continue
                assert x == y and e == 1 and f == g == 0 and x in (2, 3), (
                    x,
                    y,
                    e,
                    f,
                    g,
                    r,
                    s,
                    z,
                    w,
                    k,
                    j,
                )
                left.add((j, x, k, x + z + k, y + w + k))
    return left


@cache
def supports(j, reverse, basis, limit, minimum):
    scan = geometry(23 + j // 4, j % 4, reverse)
    dp = [{(0, 0): 0}] + [{} for _ in range(65)]
    for c in range(65):
        live = finished = outside = 0
        for a in range(c, max(-1, c - limit - 1), -1):
            if a < c:
                pos = 63 - a if reverse else a
                outside += not (pos < 4 or 28 <= pos < 36 or pos >= 60)
            if a == 0:
                for i in range(9):
                    if scan[a] >> i & 1:
                        if scan[64 + i] < c:
                            finished += 1
                        else:
                            live |= 1 << i
            elif a < 64:
                if c == 64 or c - a >= 11:
                    finished += scan[a].bit_count()
                else:
                    live |= scan[a]
            gain = (live & basis).bit_count() - int(
                (live and not live & ~basis) or (live & 257) == 1
            )
            for (d, other), bound in dp[a].items():
                key = (d + c - a, other + outside)
                if key[0] <= limit and key[1] <= limit - minimum:
                    dp[c + 1][key] = max(
                        dp[c + 1].get(key, -1), bound + finished + gain
                    )
    return max(dp[65].values(), default=-1)


def final_cases(left):
    assert {t for _, t, *_ in left} == {2, 3}
    for j, t, k, a, b in left:
        for d in [a, b]:
            for chosen in combinations(range(1, 8), t - 1):
                basis = 1 + sum(1 << i for i in chosen)
                cap = min(supports(j, r, basis, d, 0) for r in range(2))
                if cap < k:
                    continue
                assert 4 in chosen, (j, t, k, a, b, chosen)
                cap = min(supports(j, r, basis, d, 12) for r in range(2))
                assert cap < k, (j, t, k, a, b, chosen)


def budget():
    c = F(sum((16 - abs(i)) ** 2 for i in range(-15, 16)), 16**4)
    assert (q * eta**4 * c**8) ** 512 * q**64 < F(1, 2**336)
    wrap = (eta * F(5, 8)) ** 256
    assert wrap < F(1, 2**173)
    predictions = 20 * (54 * 4 * 9 * 6 + 2 * 2 * 512 * 128 * 9 + 2 * 2 * 256)
    assert predictions < 2**26
    extra = (
        F(predictions, 2**187)
        + 128 * wrap
        + F(40 * 18, 2**168)
        + F(40 * 9, 2**500)
        + F(80, 2**2000)
    )
    assert extra < F(1, 2**157)
    late = F(2, 2**151) + extra + 48 * 256 * eta**64 / 2**166
    assert late < F(1, 2**149)
    fourth = F(76, 2**150) + 2 * 8 * 12 * 256 * eta**64 / 2**166
    high = F(512, 2**160)
    cap = (fourth + high + F(1, 2**149)) * 2**136
    assert cap < F(5, 1000)
    print("auxiliary upper in units of 2^-136", float(cap))


for j in geometries:
    check_wrap(j)
    check_first(j)
word_cost()
runs = run_tables()
pending = remaining()
print("last profiles", sorted({(t, k, max(a, b)) for _, t, k, a, b in pending}))
final_cases(pending)
budget()
print("all 24 low bands, separate half comparisons")
