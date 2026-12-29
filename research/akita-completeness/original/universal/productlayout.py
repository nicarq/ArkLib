import itertools

from thirdlayout import images, indices, origin, q

assert __debug__


def _check():
    ordinary = [(3, 54), (7, 218), (11, 88), (15, 204), (19, 236), (23, 46), (59, 250)]
    ordinary += [(t, c) for t in (55, 58) for c in (2, 32, 68, 128)]
    constant = [(15, 6), (23, 70), (3, 198), (19, 38), (3, 102), (55, 230)]
    rows = ordinary + constant
    d = 2048
    slots = set()
    for t, c in rows:
        s, r = divmod(256 * t + c, 6)
        assert r == 0 and c + 6 <= 256 and 0 < s // 5 < 512
        assert (32 if (t, c) in constant else 4) * 128 ** (s % 5) <= q // 2
        slots.add(s)
    assert len({s // 5 for s in slots}) == len(rows) == 21
    assert {((256 * t + c) // 6) for t, c in constant} == {
        145,
        161,
        641,
        817,
        993,
        2385,
    }
    assert 32 * 51 <= 112347
    for a in [4 * i for i in range(-51, 52)] + [32 * i for i in range(-51, 52, 2)]:
        z = a
        digits = []
        for _ in range(6):
            z, x = divmod(z + 4, 8)
            digits.append(x - 4)
        assert z == 0
        if abs(a) <= 4 * 51:
            assert digits[3:] == [0, 0, 0]
        if a % 64 == 32:
            assert digits[:2] == [0, -4] and digits[4:] == [0, 0]

    b = 315
    t0 = 16768 + 11 * b
    assert divmod(t0, 256) == (79, 9)
    active = {t for t, c in rows} | {79, 109}
    assert not active & set(range(27, 55)) and len(active) * 31 * 4 <= 1911
    a = (16768 + 11 * 1024) * d + 256 * 11
    outer = a + 11 * d
    f = outer + 9 * 256 * 11
    v = f + 32 * (d + 256)
    g = v + 2 * 128 * 11
    assert g + 2 * 128 * 32 + 2 * 64 * 11 == 57546368
    ranges = [((256 * t + c) * d, (256 * t + c + 3) * d) for t, c in ordinary]
    ranges += [((256 * t + c + 1) * d, (256 * t + c + 4) * d) for t, c in constant]
    ranges += [
        (t0 * d, (t0 + 11) * d),
        (a, outer),
        (outer + 22 * 256, outer + 33 * 256),
    ]
    ranges += [(f + i * d + 512, f + i * d + 768) for i in range(32)]
    ranges += [
        (v, v + 128 * 11),
        (g, g + 128 * 32),
        (g + 2 * 128 * 32, g + 2 * 128 * 32 + 64 * 11),
    ]
    assert b // 128 == 2
    assert {x // d // 256 for l, r in ranges for x in (l, r - 1)} == active

    def cells(c):
        return sorted(
            (t, max(l - i, 0), min(r - i, d))
            for t in active
            for l, r in ranges
            if (i := (256 * t + c) * d) < r and l < i + d
        )

    cols = {c for c in range(256) if cells(c)}

    def live(z):
        if z[0] == "Z":
            return z[1] in cols
        if z[0] in ("T", "O"):
            return z[1] in active
        if z[0] == "bitsB":
            return z[2] != 1
        return z[0] != "pad"

    for c in (2, 32, 68, 128):
        assert cells(c) == [(55, 0, d), (58, 0, d)]
    for c in (160, 170, 181, 192):
        assert cells(c) == [(109, 0, 256)]
    assert cells(10) == [(79, 0, d)] and cells(138) == [(109, 0, d)]
    for row, col, c in [(0, 98, 2), (1, 514, 32), (3, 194, 68)]:
        assert not live(origin(row, 0)) and origin(row, col) == ("Z", c, 0)
        assert (row * 1024 + col) % 16 == 2
    assert [3 * i // 8 for i in indices] == [0, 1, 3]
    others = {3: 54, 7: 218, 11: 88, 15: 204, 19: 236, 23: 46, 55: 32, 59: 250}
    root = slots | set(range(32)) | set(range(11 * (b % 128), 11 * (b % 128 + 1)))
    assert not slots & set(range(9, 20))
    for t, c in others.items():
        assert {s for s, l, r in cells(c)} & others.keys() == {t}
        assert c not in root and (t, c) in ordinary
    for i in indices:
        low = sorted(
            o for k in (i, 512 + i) for r in range(30) if live(o := origin(r, k))
        )
        assert low == [
            ("Z", c, h)
            for c, h in (
                (10, 2),
                (32, 0),
                (128, 0),
                (138, 2),
                (160, 0),
                (170, 2),
                (181, 1),
                (192, 0),
            )
        ]
        assert origin(6, i) == ("Z", 128, 0) and origin(1, i + 512) == ("Z", 32, 0)
        for k, readings, extra in [
            (341 + i, [7, 15, 23, 55, 79], {0: 7, 3: 71, 9: 199}),
            (853 + i, [3, 11, 19, 59], {1: 39, 4: 103, 10: 231}),
        ]:
            assert (3 * k + 1) % 512 == 3 * i
            column = [origin(r, k) for r in range(30)]
            assert [o[1] for o in column if o[0] == "T" and live(o)] == readings
            for r, c in extra.items():
                assert origin(r, k) == ("Z", c, 0)
                assert cells(c) == [
                    (next(t for t, cc in constant if cc + 1 == c), 0, d)
                ]

    slices = list(itertools.pairwise([0, 27, 55, 82, 110]))
    bs = {
        8 * (t - l) + i
        for l, h in slices
        for t in active
        if l <= t < h
        for i in range(8)
    }
    ds = {2 * t + i for t in active for i in range(2)}
    assert 120 == 8 * 15 and 120 in bs and 120 not in root | cols | ds
    used = root | cols | bs | ds
    pivots = {16: 20, 22: 20, 3: 12, 9: 36, 10: 14, 29: 42}
    addresses = {64 * m + pivots[t] for _, t, m in images}
    assert len(addresses) == len(images) == 15 and not addresses & used
    for _, t, m in images:
        u = pivots[t]
        for i in range(16):
            z = origin(t, 16 * u + i)
            if t in (16, 22):
                assert z == ("T", 7 if t == 16 else 55)
                assert (t * 1024 + 16 * u + i - 15808) % 128 == i
            if t in (3, 9, 10):
                c = {3: 68, 9: 204, 10: 218}[t]
                assert z == ("Z", c, 0)
                if t != 3:
                    assert cells(c) == [(15 if t == 9 else 7, 0, d)]
            if t == 29 and i < 2:
                assert z == ("bitsB", 30, 0)
            for _, r, m2 in images:
                if m2 == m and list(pivots).index(r) < list(pivots).index(t):
                    assert not live(origin(r, 16 * u + i))
    assert 224 * (q - 9) * (2**28 - 99) * 344 > 4815 * q**2
    print("block", b, "slots", sorted(slots), "free", sorted(addresses))


if __name__ == "__main__":
    _check()
