from collections import Counter
from fractions import Fraction as F

from tables import Q, bits

TRANSFER = F(251, 250)
TEMPLATES = 11


def digit_address():
    ordinary = 2048
    excluded = set()
    i = 109 * 256 * ordinary + 128 * ordinary
    sections = [
        (256, 11, False),
        (2048, 11, True),
        (8 * 256, 11, True),
        (256, 11, True),
        (8 * 256, 32, False),
        (256, 32, True),
        (128, 11, True),
        (128, 11, True),
        (128, 32, True),
        (128, 32, True),
        (64, 11, True),
        (64, 11, True),
    ]
    for size, planes, unknown in sections:
        end = i + size * planes
        indices = range(i // ordinary, (end - 1) // ordinary + 1)
        if unknown:
            excluded.update(j % 256 for j in indices)
        i = end
    assert (i + ordinary - 1) // ordinary - 109 * 256 == 195
    assert excluded == set(range(129, 153)) | set(range(184, 195))
    assert 8 * 256 * 32 == 32 * 2048
    assert 256 * 32 == 4 * 2048
    assert 4 * 256 * 32 == 16 * 2048
    start = 15808 * 128 + 110 * 2048 * 8 - 29 * 1024 * 128
    assert start == 12 * ordinary
    start += 512 * 8 + 2048 * 8
    assert start == 22 * ordinary and 256 * 8 == ordinary
    start += 5 * 256 * 8
    for width, products in [(128, 4 * 256), (64, 128)]:
        start += 32 * (products + 2 * width) + 2 * width * 8
    assert start == 840 * 128
    print(
        "unfixed S1 suffix columns",
        len(excluded),
        "first quotient offset",
        22,
        "target tape width",
        (start + 2047) // 2048,
    )
    return excluded


def template_pivots():
    rows = range(66, 77)
    for c in [0, 224]:
        assert {(256 * r + c - 16768) % 11 for r in rows} == set(range(11))
    pivots = {
        (r, c) for r in rows for c in range(224, 235) if (256 * r + c - 16768) % 11 == 0
    }
    assert (
        len(pivots) == len({r for r, c in pivots}) == len({c for r, c in pivots}) == 11
    )
    for r in range(66, 98):
        for c in range(256):
            i, u = divmod(256 * r + c - 16768, 11)
            assert divmod(256 * (r + 11) + c - 16768, 11) == (i + 256, u)
    fee = 22 * F(2 * ((Q + 7) // 8 + 2), Q) ** 256
    print("template pivots", len(pivots), "failure exponent", bits(fee))
    return fee


def sources():
    rows = Counter()
    for j in range(512):
        pairs = [171 * (j - d) % 512 for d in range(3)]
        for split in (False, True):
            active = set(range(16, 22)) | set(range(24, 29))
            if split and max(pairs) < 448:
                active.add(22)
            rows[split, len(active)] += 1
            sites = []
            for v in pairs:
                cells = []
                for b in sorted(active):
                    for offset in (v, v + 512):
                        x, t = divmod(1024 * b + offset - 15808, 128)
                        assert 0 <= x < 60 or 66 <= x <= 108
                        label = x if x < 60 else 66 + (x - 66) % 11
                        half = 2 * (t // 16) + t % 2
                        cells.append((label, half))
                assert len({x for x, t in cells}) == 2 * len(active)
                sites.append(set(cells))
            assert not sites[0] & sites[1]
    assert rows == {(False, 11): 512, (True, 11): 192, (True, 12): 320}
    print("columns by split and count", sorted(rows.items()))


def block15():
    strip = range(32, 64)
    where = [
        divmod(15 * 1024 + 16 * k + t - 15808, 128) for k in strip for t in range(16)
    ]
    assert Counter(x for x, h in where) == {0: 64, 1: 128, 2: 128, 3: 128, 4: 64}
    assert len(set(where)) == 512
    n = 5 * 2048 + 2047 + 9 * 511
    fee = 10 * F(Q**128 * (33**2) ** n, Q**8192)
    print("block 15 scalar charge and exponent", n, bits(fee))
    return fee


def block29(excluded):
    ranks = 60 + 5 + 1 + TEMPLATES + 1
    p = 2 * 2047 + 2 * 511 + 511 + 255 + 4 * 511
    assert p == 7926 and ranks == 78
    starts = []
    for a in range(10):
        target = {64 * a + k for k in range(53)}
        support = set(range(16, 216)) - excluded - target
        comp = set(range(224, 256)) if a < 3 else set()
        assert not comp & (target | excluded | support)
        assert not set(range(216, 224)) & (comp | support)
        assert not set(range(16)) & (comp | support)
        cap = ranks - (11 if comp else 0)
        starts.append((len(support), cap, len(support) - cap))
    gap = min(v[2] for v in starts)
    print("first product restrictions", starts)
    assert gap == 45
    r = 36
    rate = F(Q**2, 16 ** (8 * gap))
    assert 0 < rate < 1
    rank = 20 * Q**512 * 16**p * rate**r / (1 - rate)
    d = 255 - 128 - 3 * (r - 1)
    assert d == 22
    loss = F(10, 2 * Q ** (d // 2))
    print("gap, rank and joint exponents", gap, r - 1, bits(rank), bits(loss))
    return rank + loss


def block14():
    assert (256 * 64 + 255) < 16768
    widths = set()
    for j in range(128):
        offered = set()
        for u in range(11):
            for lane in range(16):
                plane, k = divmod(2048 * u + 16 * j + lane, 256)
                g, d = divmod(plane, 11)
                coord = (g * 256 + k, d)
                assert coord not in widths
                widths.add(coord)
                offered.add(coord[0])
        assert len(offered) == 128
    assert len(widths) == 11 * 2048
    loss = 128 * F(5 * 8**10, Q) ** 128 / 5**49
    print("block 14 coverage and failure exponent", len(widths), bits(loss))


def main():
    excluded = digit_address()
    template = template_pivots()
    sources()
    block14()
    extra = TRANSFER * (
        block15() + block29(excluded) + template + F(1, 2**128) + F(1, 2**100)
    )
    assert extra < F(1, 2**98)
    assert extra + F(1, 2**63) < F(1, 2**59)
    print("selected extras below 2^-98, total image comparison below 2^-59")


if __name__ == "__main__":
    main()
