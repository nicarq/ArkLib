from fractions import Fraction
from math import log2

from suffix import checkwindows, layout, window

assert __debug__


def prior():
    checkwindows()
    layout()
    assert {i // 10 for i in range(162, 226)} == set(range(16, 23))
    assert 16 * 1024 >= 15808 and 23 * 1024 <= 24128
    lo = sum(i % 10 < 4 for i in range(162, 226))
    assert lo == 26
    n = 384
    high = 64 - lo
    assert high == 38
    losses = []
    for r in range(1, 257):
        loss = high * r if r < 64 else 128 * high
        losses.append(2 * (8 * n * r - loss - 2558) - 8 * (2 + 64 * r))
    assert min(losses) == 424
    assert 256 * 8 * 2 * 2**400 < 2 ** min(losses)
    excluded = {151, 152} | set(range(184, 195))
    d = 2558 + 3 * 511 + 255 + lo * 128
    assert d == 7674
    order = [65, 109, *range(67, 109)]
    assert min(len(window(t) - excluded) - 65 - j for j, t in enumerate(order)) == 26
    assert 2 * (26 * 1024 - d) - 32 * 1024 > 5000
    C = (window(66) | set(range(16, 32))) - excluded
    x = (256 * 66 - 16768) * 8
    assert all(
        (x + 8 * i) // 11 * 11 >= x and ((x + 8 * i + 7) // 11 + 1) * 11 <= x + 2048
        for i in C
    )
    assert len(C) == 211
    assert 2047 - 1920 == 127
    assert min(2 * ((len(C) - 109) * r - d) - 64 * r for r in range(128, 2049)) > 2500
    assert 4 * (8 * (136 - 110) * 128 - d - 4095) - 32 * 512 > 42000
    assert 2**32 * (2**2100 + 2**1210 + 1) < 2**2300


def keep(k):
    return not (224 <= k < 352 and k % 16 in (0, 15) or 384 <= k < 416)


def common():
    omitted = set()
    for i in [*range(128), *range(1920, 2048)]:
        for plane in range(8):
            omitted.add((29920 + 16 * plane + i // 128) % 512)
    omitted.update(i % 512 for i in range(30048 + 32, 30048 + 64))
    assert omitted == {k for k in range(512) if not keep(k)}
    return {
        j for j in range(512) if all(keep(((512 * r + j) // 3) % 512) for r in range(6))
    }


def cube(s, w):
    return tuple(s + x + y + t for x in (0, 16) for y in (0, 32) for t in (0, w))


def check(r, good):
    def low(j):
        return (512 * r + j) % 3 == 0

    l = Fraction(1, 8**4)

    def origins(w):
        z = min(16, w)
        return [
            s
            for s in range(512)
            if not s & (48 + w) and s % z < z - 2 and set(cube(s, w)) <= good
        ]

    loss = Fraction(0)
    for w in (8, 64, 128, 256):
        H = origins(w)
        for s in H:
            hits = [j for j in cube(s, w) if low(j)]
            assert len(hits) in (2, 3)
            assert len({j & 48 for j in hits}) == len(hits)
            assert {j & w for j in hits} == {0, w}
            if w == 64:
                for i in (16, 32, 64):
                    assert any(
                        (u ^ v) & (112 - i) == 112 - i for u in hits for v in hits
                    )
        m = sum(sum(low(j) for j in cube(s, w)) == 2 for s in H)
        loss += (2 * l) ** m * (l + l * l) ** (len(H) - m)
    assert len(origins(64)) == 33
    loss += 3 * (2 * l) ** 33

    def count(m, a):
        active = set()
        for j in good:
            if j & m == a or not low(j) or j % 16 >= 14:
                continue
            for k in (16, 32, 48):
                ref = (j & ~m) | a
                if j ^ k in good and ((j & m) < a or {ref, ref ^ k} <= good):
                    active.add(j & ~48)
        return len(active) - (2 ** m.bit_count() - 1)

    for m in range(1, 8):
        for a in range(8):
            if a & m == a:
                d = count(m, a)
                assert d >= 30
                loss += l**d
    n = min(
        sum(low(s) and s <= 509 and s & b == v for s in good)
        for b in (8, 16, 32, 64, 128, 256)
        for v in [0, b]
    )
    assert n >= 45
    face = l ** (n - 1)
    density = Fraction("2.02")
    assert density * face < Fraction(1, 2**350)
    cost = density * (loss + 6 * face)
    assert cost < Fraction(1, 2**219)
    print(r, n, -log2(cost))


if __name__ == "__main__":
    prior()
    good = common()
    assert len(good) == 377
    for r in range(6):
        check(r, good)
