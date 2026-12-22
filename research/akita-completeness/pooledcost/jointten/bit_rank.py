from fractions import Fraction as F
from itertools import pairwise, product
from math import comb

from rowbounds import Q


def geometry():
    native = [(i, j) for i in range(1024) for j in range(11)]
    assert 16768 + len(native) == 109 * 256 + 128
    for r, lo, hi in [(108, 195, 256), (109, 32, 128)]:
        start = 256 * r + lo - 16768
        finish = 256 * r + hi - 16768
        covered = sorted(
            {i for i, j in native[start:finish] if j == 0 and 11 * i + 10 < finish}
        )
        assert covered and all(
            native[11 * covered[0] + j] == (covered[0], j) for j in range(11)
        )
        print("row, interval, complete native labels", r, (lo, hi), covered)
    offsets = (29 * 1024 - 15808) * 128 // 8
    assert offsets == 108 * 2048 + 1024
    assert [divmod(offsets + k * 256, 2048) for k in range(12)] == [
        (108, k * 256) for k in range(4, 8)
    ] + [(109, k * 256) for k in range(8)]
    cuts = (0, 27, 55, 82, 110)
    assert max(b - a for a, b in pairwise(cuts)) * 8 == 224
    assert 110 * 512 * 8 // 2048 == 220
    assert 12 * 2048 // 8 == 3072
    print("last T1 stream begins at row and word", divmod(offsets, 2048))
    print("L1 address bounds for T1/A1, B1 and D1", 256, 224, 220)
    assert 2 * 15**2 < Q and 2 * 7**2 < Q and Q % 8 == 5
    assert Q == 2**32 - 99


def planes():
    start = 128 * 2048 + (256 + 2048 + 9 * 256) * 11
    assert divmod(start, 2048) == (152, 1536)
    destinations = [[None for _ in range(8)] for _ in range(31)]
    for t, b, j in product(range(32), range(8), range(256)):
        x = start + t * 2048 + 256 * b + j
        k, rem = divmod(x, 2048)
        if 153 <= k < 184:
            assert rem == ((b - 2) % 8) * 256 + j
            destinations[k - 153][b] = t
    for b in range(8):
        assert [v[b] for v in destinations] == list(range(int(b < 2), 31 + int(b < 2)))
    print(
        "31 full planes, first and last column by band",
        destinations[0],
        destinations[-1],
    )


def lower_bound(r, active):
    assert active >= 2 and r <= 8 * active
    return 32768 * active - 3072 * r - 32 * 256


def price():
    assert F(2**32, Q) ** (1024 * 256) < 2
    assert min(lower_bound(8 * b, b) for b in range(2, 257)) == 8192
    band = F(2, 2**8192)
    words = 31
    sparse = sum(comb(words, k) * 2 ** (2048 * k) for k in range(4))
    lean_sparse = 2 ** (words + 2048 * 3)
    assert sparse <= lean_sparse
    missing = F(2, Q) ** 256
    bits = 2 * sparse * missing
    relaxed = 2 * lean_sparse * missing
    single = F(2 * Q**64, 2 ** (8 * 522)) * F(2**32, Q) ** 3072
    two = (
        F(Q**128 * 16**1000, Q**1024)
        + F(Q**128, 2 ** (8 * 522 + 4 * 1001)) * F(2**32, Q) ** 3072
    )
    for h in range(8695):
        y = max(0, h - 7670)
        loss = (7670 - h + y) // 4
        rank = y + 2048 - loss
        assert 4 * rank >= 522 + h + 3 * y
        assert 32 * rank >= 2048 + 8 * h + 2128
        assert (h <= 1000 and 32 * 1024 >= 4096 + 4 * h + 4000) or (
            h > 1000 and 32 * rank >= 4096 + 4 * h + 4000
        )
    native = F(8**4096, Q**2048)
    occupied = F(2, Q**2048)
    total = F(1000421, 10**6) * (band + bits + native + occupied + 6 * (single + two))
    relaxed_total = total + F(1000421, 10**6) * (relaxed - bits)
    for label, risk, exponent in (
        ("B0 band", band, 8190),
        ("sparse bits", bits, 1778),
        ("all masks over three positions", relaxed, 1759),
        ("one small sign", single, 2126),
        ("both small signs", two, 4000),
        ("selected six jointly", total, 1778),
        ("selected with loose mask count", relaxed_total, 1759),
    ):
        assert risk * 2**exponent < 1, label
        print(label, "< 2^-" + str(exponent))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    geometry()
    planes()
    price()
