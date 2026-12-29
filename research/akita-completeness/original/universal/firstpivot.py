from fractions import Fraction as F

from whole150 import partners, tile

assert __debug__
q = 2**32 - 99


def floor_bits(m):
    return (16 * 1024 * m - 512 * m) // 3


def gain(m, deficiency, scalars):
    zero = floor_bits(m) - 32768 * deficiency
    if not scalars:
        return zero
    return min(zero, floor_bits(m - 1) - 32 * scalars - 32768 * deficiency)


def windows():
    openings = 0
    distinct = set()
    for r in range(23, 29):
        first = 4 + 8 * (r - 16)
        for b in range(10):
            t = tile(r, b)
            assert t not in distinct
            distinct.add(t)
            _, low, d = partners(r, [b])
            assert d in (0, 128)
            openings += int(bool(d))
            need = 1 + int(bool(d))
            assert gain(need, 0, d) >= 1194
            assert (need + 8) <= 11
            for i in range(max(66, first + 1), first + 8):
                p = (15808 + 128 * i - 1024 * r) // 16
                assert 0 <= p <= 56
                frozen = set(range(64 * b + p, 64 * b + p + 8))
                frozen.update(64 * a + j for a in low for j in range(64))
                assert len(frozen & set(range(256))) <= 72
                start = 256 * i - 16768
                whole = [
                    j for j in range(256) if (start + j) % 11 == 0 and j + 11 <= 256
                ]
                assert len(whole) >= 22
                assert any(not frozen.intersection(range(j, j + 11)) for j in whole)
    assert len(distinct) == 60
    print(openings, "with an opening,", 60 - openings, "without")


def bounds():
    assert floor_bits(1) == 5290
    assert 2 * 7**2 < q
    assert 2 * 99 * 25 * 2048 < 2**32
    assert (2 * F(2**32, q) ** (25 * 2048) * (256 + 1) * (1 << 343)) < 1 << 356
    assert 64 * (F(1, 2**336) + F(1, 2**343) + F(1, 2**18000)) < F(1, 2**329)
    assert gain(2, 0, 128) == 1194
    for d in range(6):
        print(
            d,
            [next(m for m in range(1, 257) if gain(m, d, s) >= 356) for s in (0, 128)],
        )
    for k in range(1, 9):
        words = 2048 * k
        bits = F(4657 * words, 4000) - 2048 * k
        assert bits >= 336 * k
        assert bits - 24 * 8 * k >= 144 * k


if __name__ == "__main__":
    windows()
    bounds()
