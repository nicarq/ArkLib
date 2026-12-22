from fractions import Fraction as F
from math import ceil

from prefix_layout import FIELD, Q


def mask_slots():
    for b in range(12):
        lo = 32 if 6 <= b <= 9 else 0
        labels = set()
        for i in range(1024):
            slots = {}
            for t in range(16768 + 11 * i, 16779 + 11 * i):
                r, h = divmod(t, 256)
                if r < 109 and lo <= 3 * h - 64 * b <= 62:
                    slots[r] = 1 + slots.get(r, 0)
            if slots and max(slots.values()) >= 5:
                labels.add(i)
        assert len(labels) > 47
        print("response block, labels supplying five slots", b, len(labels))
    limit = Q**128 * 16**2048 + 2 * Q**64 * 256**1024
    pairs = F(limit**2 * 8 ** (256 * (88 - 40)), Q**2048)
    assert pairs < F(1, 2**4000)
    start = F(1, 2**129)
    end = F(1, 2**128)
    assert start * end + pairs < end**2
    print("response list and raw hit exponents", 4000, 128)


def native(lo, hi):
    return [
        i
        for i in range(1024)
        if lo <= (16768 + 11 * i) // 256 == (16778 + 11 * i) // 256 < hi
    ]


def late():
    for b in range(23, 29):
        start = 8 * b - 124
        assert (64 * b - 988) == 8 * start + 4 and start + 8 <= 108
        available = native(max(start, 66), start + 9)
        print(
            "product block, first and last rows, whole labels",
            b,
            start,
            start + 8,
            len(available),
        )
        assert len(available) > 47
    for b, l, r in ((14, 64, 96), (15, 98, 109)):
        assert 12 * 64 + 2 * l >= 64 * b and 12 * 64 + 2 * r <= 64 * (b + 1)
        available = native(l, r)
        assert len(available) > 47
        print("opening block, whole labels", b, len(available))
    d = 1024
    assert 256 < Q
    cost = F(Q**128 * 16 ** (2048 + d) + 2 * Q**64 * 256 ** (2048 + d), Q**d)
    assert cost < F(1, 2**6100)
    print("list bound at the minimum positive product rank", 6100)
    return cost


def final():
    eligible = native(66, 109)
    for a in range(10):
        excl = {64 * a + k for k in (12, 13, 26, *range(43, 53))}
        assert len(excl) == 13
        good = sum(
            not {2 * r, 2 * r + 1} & excl
            for i in eligible
            for r in [(16768 + 11 * i) // 256]
        )
        assert good > 47
        print("last target, labels avoiding the thirteen addresses", a, good)
    assert (Q**2 - 1) ** 2 < (Q - 1) * (FIELD - 1)
    grid = F(2**32, Q) ** 256
    lanes = grid * sum(F(8) ** (j - 128) for j in range(14))
    assert lanes < F(1, 2**344)
    first = F(1, FIELD**3) + F(9**1022, Q**128)
    second = F(1, FIELD**3) + F(3 ** (2048 + 1022), Q**256)
    assert max(first, second) < F(1, 2**340)
    print("lane and character exponents", 344, 170)
    return 10 * (lanes + F(28 * 9, Q))


def example():
    for rank in range(1, 65):
        pairs = [(0,) if g == 0 else (5 * g, 5 * g + 704) for g in range(rank)]
        assert len(set().union(*map(set, pairs))) == 2 * rank - 1
        assert all(max(x) < 1408 and len({j // 5 for j in x}) == len(x) for x in pairs)
        assert all(128 ** (j % 5) < Q // 2 for x in pairs for j in x)
        labels = [pairs[i % 64 % rank] for i in range(1024)]
        assert len(set(labels)) == rank and labels[0] == (0,)
        assert labels[64:] == labels[:-64]
        used = set().union(*map(set, pairs))
        assert [j for j in range(640) if (j in used) != (j + 704 in used)] == [0]
    print("periods checked for ranks 1 through 64 with one determined entry")


def total():
    example()
    mask_slots()
    cap = late()
    slot = F(2, 4**2048)
    lit = F(2, 8**128)
    small = 9 * 20 * Q**64 * F(33**2, Q) ** 1024
    loss = (
        120 * F(1, 2**128)
        + 70 * cap
        + 60 * slot
        + 2 * lit
        + 40 * F(12, Q)
        + small
        + final()
    )
    price = F(1000421, 10**6) * loss
    print("extra image price ppb", ceil(price * 10**9))
    assert price < F(701, 10**9)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    total()
