from fractions import Fraction as Q
from itertools import chain

import shortproduct as short
from prefixweighted import regions

assert __debug__

SETS = (
    tuple(range(8)),
    tuple(range(8, 16)),
    (*range(18, 24), 26, 27),
    tuple(range(28, 36)),
    (*range(38, 44), 46, 47),
    tuple(range(48, 56)),
    (*range(58, 62), 16, 17, 36, 37),
    (62, 63, 24, 25, 44, 45, 56, 57),
)
QUOTAS = (1120, 800) + (512,) * 6
CAPS = (79500, 86000)
PRICES = (
    (2000, 21000, 6210, 5490, 49170, 54660),
    (6000, 22400, 8820, 6940, 58980, 65920),
)
SMALL = 160
LARGE = 173
RHO = Q(2**32, 2**32 - 99)


def group_products(tiles):
    d = regions()
    used = {i for z in tiles for i in d[z]}
    raw = {i for i in used if i >= 160}
    opened = used - raw
    late = {i for i in raw if i >= 230}
    early = raw - late
    assert all(120 <= i < 140 for i in opened)
    assert len({i % 10 for i in opened}) == len(opened)
    assert len({i // 10 for i in late}) <= 1
    left = {min(j for j in early if j % 10 == i % 10) for i in early}
    right = raw - left
    assert not right & left and left | right == raw
    assert len({i % 10 for i in right}) == len(right)
    if late:
        assert all(i % 10 >= 4 for i in right)
    return used


def layouts():
    assert sorted(chain.from_iterable(SETS)) == list(range(64))
    assert len(SETS) == 8
    all_paid = set()
    d = regions()
    for g, tiles in enumerate(SETS):
        assert len(tiles) == 8
        assert sum(z < 10 for z in tiles) == (8, 2, 0, 0, 0, 0, 0, 0)[g]
        paid = group_products(tiles)
        assert not paid & all_paid
        all_paid |= paid
        for z in tiles:
            assert 160 + (z + 2) % 64 in d[z]
            assert all((i + 30) % 64 == z for i in d[z])
            cols = range(8 * z, 8 * z + 8)
            for j in cols:
                ids = [(3312 + 8 * i + j % 8) % 512 for i in range(300)]
                assert ids.count(j) + int(j < 240) == 5 + int(j < 80)
    assert all_paid == set(range(120, 140)) | set(range(160, 230)) | {
        i for i in range(230, 290) if i % 10 >= 4
    }
    assert len(all_paid) == 126


def grid(rate, k, center):
    step = short.STEP
    base = (step + rate) ** k
    div = step**k
    a, b = [], []
    for w in (1, 2):
        a.append(
            sum(base ** (w * x * x) * div ** (w * (64 - x * x)) for x in range(-8, 8))
        )
        b.append(16 * div ** (64 * w))
    return (
        RHO**128 * Q(a[0], b[0]) ** 32 * Q(a[1], b[1]) ** 96 <= Q(base, div) ** center
    )


def budgets():
    for rate, response, opening, images, c0, c1 in PRICES:
        assert 4816 <= images <= opening
        assert c0 == response + opening + 4 * images
        assert c1 == c0 + images
        assert grid(rate, 4, images)
        assert grid(rate, 8, opening)
        assert grid(rate, 1, (response - 1024) // 4)
    rate, _, _, _, c0, c1 = PRICES[1]
    for v, c in zip(CAPS, (c0, c1), strict=True):
        assert Q(short.STEP + rate, short.STEP) ** (v - c) > 2**LARGE
    assert sum(QUOTAS) * 10**8 == short.PRICE
    rate, _, _, _, c0, c1 = PRICES[0]
    checked = set()
    for tiles, q in zip(SETS, QUOTAS, strict=True):
        j = 8 * sum(z < 10 for z in tiles)
        counts = (64 - j, j)
        if (counts, q) in checked:
            continue
        short.budget(
            12,
            rate,
            c0,
            c1,
            SMALL,
            weights=(32, 5),
            counts=counts,
            price=q * 10**8,
            caps=CAPS,
        )
        checked.add((counts, q))
    assert len(checked) == 3
    total = Q(8, 2**SMALL) + Q(512, 2**LARGE)
    paid = total * 2 ** (136 + 20)
    assert paid == Q(129, 256)
    common = Q(49, 100000) + Q(2**136, 2**147) + Q(2**136, 2**1490)
    assert paid + common + Q(48, 100) < Q(992, 1000)


if __name__ == "__main__":
    layouts()
    budgets()
