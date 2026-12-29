from fractions import Fraction as Q
from math import factorial

from coverprice import UNIT, chain, cover, eta, q, response, up

assert __debug__
D = 2048
FIRST = 16768
RHO = Q(1001, 1000)
EXTRA = tuple(up(256 * r, 6) + 1 for r in range(15, 60))
SLOPES = (
    (4, 60, 5500, 80, 19600, 86401294),
    (4, 60, 5724, 56, 19600, 90791694),
    (4, 60, 10524, 104, 63800, 273902496),
    (5, 25, 5724, 32, 69900, 302473658),
    (5, 25, 5500, 240, 69800, 286831353),
)


def packets():
    out = []
    for t in range(66, 109):
        possible = [a for a in range(1024) if 0 <= FIRST + 11 * a - 256 * t <= 245]
        n = 15 if t < 108 else 11
        out.extend(possible[:n] if t % 2 == 0 else possible[-n:])
    return tuple(out)


PACKETS = packets()
ROWS = tuple((FIRST + 11 * a) // 256 for a in PACKETS)
COLS = tuple((FIRST + 11 * a) % 256 for a in PACKETS)


def native_index(p):
    b, s = divmod(p, 64)
    return 10 * s + (b + s) % 10


def layout():
    assert len(set(PACKETS)) == len(PACKETS) == 641
    assert set(ROWS) == set(range(66, 109))
    assert all(ROWS.count(t) <= 15 for t in range(110))
    assert all(c <= 245 for c in COLS)
    assert {native_index(p) for p in range(640)} == set(range(640))
    assert min(EXTRA) >= 640 and max(EXTRA) < 2560
    assert set(EXTRA).isdisjoint(range(1300, 1305))
    assert {6 * p // 256 for p in (*range(640), *EXTRA)} == set(range(60))
    assert all(
        ROWS[native_index(64 * b + 33)] == 88 and ROWS[native_index(64 * b + 48)] == 98
        for b in range(10)
    )
    assert 15360 + 16 * 33 in range(15808, 15808 + 128)
    assert all((6 * p) % 256 % 2 == 0 for p in (*range(640), *EXTRA))


def digit_sum(d):
    size = 8**d
    shift = 4 * (size - 1) // 7

    def count(k, x):
        cycles, left = divmod(x + shift - k * size, 8 * size)
        return cycles * size + min(left, size)

    return sum(k * (count(k, q // 2 + 1) - count(k, -(q // 2))) for k in range(-4, 4))


def affine():
    assert q == (1 << 32) - 99
    assert [((14 * digit_sum(d) + q // 2) % q) - q // 2 for d in range(11)] == [
        -21,
        231,
        -819,
    ] + [-693] * 7 + [95]
    assert 2 * 819**2 < q
    assert 2 * (641 * D - 1) + 1 < q - 1
    assert 43 * (1 << (15 * D + 2000)) < q**1024
    assert 256 - 1 < 2 * 128 < 3 * 128
    assert min(128 * n - 15 * (n - 3) for n in (3, 4, 5)) > 255


def controls():
    chunks = [
        8 * p + i
        for p in range(640, 1408)
        if p not in EXTRA
        for i in range(8)
        if (8 * p + i) % 11 < 10
    ]
    m = [sum(128 * r + i // 88 in PACKETS for i in chunks) for r in range(8)]
    print("active control counts", m)
    assert min(m) == 2334
    assert eta**D < RHO and RHO**641 < 2
    assert 2 * 2048 * (1 << 800) < 8 ** (min(m) - 2047)


def responses():
    least = 64
    for r in range(12):
        interval = range(64 * r // 3, (64 * r + 63) // 3 + 1)
        for b in range(10):
            candidates = []
            for s in range(64):
                p = 64 * b + s
                j, v = divmod(64 * r + s, 3)
                h = COLS[native_index(p)]
                if p < 32 or v or set(range(h, h + 11)).intersection(interval):
                    continue
                if any(
                    u <= j < u + 11 and t >= 88 for t, u in zip(ROWS, COLS, strict=True)
                ):
                    candidates.append(s)
            least = min(least, len(candidates))
    assert least >= 1
    assert all(ROWS[native_index(p)] < 88 for p in range(32))
    assert RHO * (1 << 1700) < 2 ** (7 * 256)
    print("least response choices", least)


def raw():
    assert q**128 * 33 ** (2 * 1024) * (1 << 17000) < q**1024
    for r in range(23, 29):
        t0 = 4 + 8 * (r - 16)
        active = set(range(max(66, t0), t0 + 9))
        sset = {i // 10 for i, t in enumerate(ROWS[:640]) if t in active}
        cols = []
        for j in range(256):
            if j % 64 in sset or (cols and j - cols[-1] < 3):
                continue
            if all(
                any(v == t and x <= j < x + 11 for v, x in zip(ROWS, COLS, strict=True))
                for t in active
            ):
                cols.append(j)
        assert len(cols) >= len(active)
        d = D * len(active)
        h = sum(256 for s in range(64) if s not in sset and t0 + (s + 4) // 8 in active)
        assert q**128 * 33 ** (2 * d) * (1 << 80000) < q**h
        print(
            "raw", r, "rows", len(active), "pivots", cols[: len(active)], "words", d, h
        )
    assert 6 * 2 * 9 * RHO * (1 << 5000) < 8 ** (7 * 256)
    for r in range(16, 29):
        start = 4 + 8 * (r - 16)
        assert any(t < 60 or 66 <= t <= 108 for t in range(start + 1, start + 8))
    assert 13 * 128 * RHO * (1 << 400) < 16**127
    assert (1 - Q(9, q)) * 224 * (Q(43, 2) * (1 << 32) - 99 * 64) / q >= 4800


def lower():
    assert [sum(1 for i in range(290) if (30 + i) % 64 == z) for z in range(64)] == [
        4
    ] * 30 + [5] * 34
    counts = {}
    for z in range(64):
        key = (
            4 if z < 30 else 5,
            60 if z < 30 else 25,
            5500 + 224 * (10 <= z < 34) + 4800 * (16 <= z <= 28),
        )
        counts[key] = counts.get(key, 0) + 8
    assert counts == {(n, w, h): m for n, w, h, m, a, b in SLOPES}
    slope = level = 0
    for n, w, h, m, a, b in SLOPES:
        assert (
            min(
                response(1, w, i) - a * (50 * i - h - 4816 * n)
                for i in range(up(14336 * n + h, 50) + 1)
            )
            >= b
        )
        slope += n * (m // 8) * a
        level += m * b
    var = (Q(sum(d**4 for d in range(-8, 8)), 16) - Q(43, 2) ** 2) * (32 + 4 * 96) * 8
    assert var == 1258816
    earlier = Q(15, 10**10) + Q(1, 1 << 100)
    tv = eta**128 - 1 + earlier
    assert tv * 8 * 14336 < 1
    assert eta**128 * var + (8 * 14336) ** 2 * earlier < 1124**2
    base = (
        Q(level, 512 * UNIT)
        + Q(5, 100000)
        + Q(150 * 10, 512 * 23)
        + Q(3316459938 * 10, 10**8 * 512 * 23)
    )
    cost = Q(slope, 512 * UNIT)
    assert eta**255 < 1 + Q(1, 10**5)
    failed = Q(2, 1 << 160) * RHO
    assert failed * 513 + (Q(2, 10**5) + 4 * failed) * Q(10, 23) < Q(1, 10**5)
    assert base - cost * 550 - Q(1, 10**5) > Q(370, 1000)
    prob = Q(549**2, 1124**2 + 549**2) - Q(48, 10000) - Q(1, 1 << 100)
    assert prob > Q(18, 100)
    print(
        "supporting bound", float(base), float(cost * 1124), "probability", float(prob)
    )
    assert 290 * (Q(12, q**4) + Q(1, 1 << 400)) < Q(1, 1 << 100)


def pinned():
    def group(n, w, h):
        y = up(4900 * n + h, 50)
        if w == 25:
            return 8 * response(1, w, y)
        amount, opts = cover()
        b, segments = chain((s, response(1, w, y + u)) for s, u in opts)
        total = 8 * b
        for gain, length in segments:
            if amount <= 8 * length:
                return total + up(gain * amount, length)
            total += 8 * gain
            amount -= 8 * length
        return total

    score = Q(
        sum(
            m * group(n, w, h)
            for n, w, h, m in (
                (5, 60, 2200, 10),
                (4, 60, 2424, 20),
                (5, 25, 2424, 4),
                (5, 25, 2200, 30),
            )
        ),
        512 * UNIT,
    )
    loss = Q(512, 1 << 161) + 30 * (
        Q(144 * 81**2, q**8) + 24 * factorial(10) * eta**40 / (1 << 175)
    )
    assert score < Q(337, 1000)
    assert loss * (1 << 136) < Q(48, 10000)
    assert 512 * RHO / (1 << 42) + Q(1, 1 << 100) < Q(1, 10**9)
    print("pinned example", float(score), "loss", float(loss * (1 << 136)))


if __name__ == "__main__":
    layout()
    affine()
    controls()
    responses()
    raw()
    lower()
    pinned()
