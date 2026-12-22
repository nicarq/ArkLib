from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from math import ceil

from cubic import compare
from cubic import report as previous
from geometry import BLOCKS, Q, g

from reference import bill, d, earlier, profile


def assembly():
    cursor = 0
    segments = []

    def store(name, n):
        nonlocal cursor
        segments.append((cursor, cursor + n, name))
        cursor += n

    store("fixed", 256 * 11)
    store("A", 2048 * 11)
    store("B", 8 * 256 * 11)
    store("D", 256 * 11)
    store("B", 8 * 256 * 32)
    store("D", 256 * 32)
    store("Y", 2 * 128 * 11)
    store("Y", 128 * 32)
    store("Z", 128 * 32 + 2 * 64 * 11)
    assert cursor == 57546368 - 28032 * 2048
    for b, needed in [(6, "AB"), (7, "BD"), (8, "BDY"), (9, "YZ")]:
        x = (64 * b // 3 - 128) * 2048
        y = ((64 * b + 63) // 3 - 127) * 2048
        assert {
            name for u, v, name in segments if u < y and v > x and name != "fixed"
        } == set(needed)


def hankel(b, m, active_min, delta):
    binary = 32 if b == 8 else 0
    extra = 2047 if b == 6 else 511
    free = 2 * (11 * (active_min - delta) - 64 - binary) - (2 * m - delta)
    assert free > 0
    first = 4 * free - extra
    second = 8 * free - extra
    assert first > 0 and second > 0
    p = F(2 * Q**16, 4**first)
    term = F(2 * Q**96, 4**second)
    ratio = F(Q**48, 4 ** (4 * free))
    assert ratio < 1
    total = p + term / (1 - ratio)
    assert total < F(1, 2**150)
    return free, first


def layout(b, active=1024):
    rows = {}
    full = {j for j in range(256) if all((3 * j + d) // 64 == b for d in range(3))}
    for i in range(active):
        for k in range(11):
            r, j = divmod(16768 + 11 * i + k, 256)
            if any((3 * j + d) // 64 == b for d in range(3)):
                rows.setdefault(r, {}).setdefault(i, []).append((j, k))
    assert len({i for row in rows.values() for i in row}) == sum(
        map(len, rows.values())
    )
    assert all(65 <= r <= (109 if b < 6 else 108) for r in rows)
    index = {}
    qualified = []
    for r, row in rows.items():
        if {j for ps in row.values() for j, k in ps} >= full:
            qualified.append(r)
        for i, ps in row.items():
            groups = {v // 11 for j, k in ps for v in range(8 * k, 8 * k + 8)}
            assert len(groups) == g(len(ps)) and max(groups) - min(groups) + 1 == len(
                groups
            )
            index[i] = 256 * len(groups) + 64 * (len(groups) < 8)
    assert sum(index.values()) <= 195072
    assert len(qualified) >= 20
    return full, rows, index, qualified


def step(b, active=1024):
    full, rows, index, qualified = layout(b, active)
    N = 2048 * len(full)
    assert len(qualified) == 44 if active == 1024 else len(qualified) >= 27
    if b == 6:
        last = (64 * b + 63) // 3
        assert 3 * last == 64 * b + 63
        end = [
            r for r in qualified if any(ps == [(last, 0)] for ps in rows[r].values())
        ]
        assert len(end) >= 4 if active == 1024 else len(end) >= 2
        assert N == 43008
        width = 195072 // 5 + 2 * 2047
        assert width == 43108
        assert 2**129 * 31**400 * F(2, 4**2048) < F(1, 2**128)
        assert 2**129 * F(2, 2**300) < F(1, 2**128)
    if b == 7:
        width = 195072 // 5 + 2 * 511
        assert N - width > 300
    if b == 8:
        assert [j for j in full if 3 * j - 64 * b < 4] == [171]
        width = (195072 + 2048) // 5 + 2 * (511 + 255)
        assert width == 40956
        assert N - width > 300
    if b == 9:
        width = (195072 + 4096) // 5 + 512
        assert N - width > 2470
    widths = []
    for a in range(10):
        margin = 0
        obs = sum(v for i, v in index.items() if i // 64 == a)
        if b == 6:
            obs += 2 * 2047
        if b in (7, 8):
            obs += 2 * 511
        if b == 8:
            obs += 2 * 255
            if a == 0:
                margin = 2048 * sum(3 * j - 64 * b < 4 for j in full)
        if b == 9:
            obs += 2 * 256 + 2 * 2048 * (a == 0)
        assert N - margin - obs > 300 if b != 9 else N - margin - obs > 2470
        widths.append(N - margin - obs)
    return min(widths)


def transfers():
    slots, w = profile()
    with redirect_stdout(StringIO()):
        prev = previous()
    base = prev
    allrows = prev
    for b in range(12):
        savings = []
        for key in slots:
            if key[0] != b or key[1] != "res":
                continue
            vals = []
            for (i,) in slots[key]:
                standard, _ = bill("res", w[key], (i,))
                ref, _, norm, _, _ = compare(w[key], i)
                err = F(1, 2**150) + w[key] * F(1, 2**97) * norm
                assert (
                    earlier * (standard + F(1, 2**150) + w[key] * F(1, 2**22))
                    < d * standard
                )
                vals.append(d * standard - earlier * (ref + err))
            savings.append(min(vals))
        assert min(savings) > 0
        n = 4 if b in BLOCKS else 10
        allrows -= sum(sorted(savings)[:n])
        if b not in BLOCKS:
            k = 6
            base -= sum(sorted(savings)[:k])
    print(
        "24 extra reference ppb",
        ceil(base * 10**9),
        "margin",
        4000000 - ceil(base * 10**9),
    )
    print(
        "72 extra reference ppb",
        ceil(allrows * 10**9),
        "margin",
        4000000 - ceil(allrows * 10**9),
    )


def report():
    assembly()
    assert 2 * 1024 * 2048 * 99 < Q
    for b, dmax in [(6, 2), (7, 10), (8, 10)]:
        for deficit in range(dmax + 1):
            v = hankel(b, 1024, 128, deficit)
            for m in range(1, 8):
                for delta in range(min(deficit, 2) + 1):
                    hankel(b, 128 * m, 128, delta)
        print(
            "block",
            b,
            "at defect",
            dmax,
            "two sign free columns",
            v[0],
            "rank one after preservation",
            v[1],
        )
    for n in (640, 1024):
        print(
            "diagonal width", n, "minimum differences", [step(b, n) for b in range(12)]
        )
    transfers()


if __name__ == "__main__":
    report()
