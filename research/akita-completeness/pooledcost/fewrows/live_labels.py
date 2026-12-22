from fractions import Fraction as F

from rowbounds import Q
from window_rank import OBSERVATIONS, slots

MISSING = 23
WINDOWS = ((6, 17, 5), (9, 8, 3), (10, 5, 2))
POWERS = (-7, 0, 17)
NATIVE = range(1024)
NEAR = (0, 1, 2, 3, 4, 5, 10, 11)


def position(i):
    return divmod(16768 + 11 * i, 256)


def complete(start, end):
    return {
        i for i in NATIVE if start <= position(i)[0] < end and position(i)[1] <= 245
    }


def verify_windows():
    for b in OBSERVATIONS:
        for length, keep, _ in WINDOWS:
            if (length == 10 and b != 6) or (length == 9 and b == 6):
                continue
            span = 12 - length
            starts = slots(b, length, 4 * span)
            first = min(starts)
            indices = range(first, max(starts) + 1, span)
            sets = [starts[j] for j in indices]
            assert sum(map(len, sets)) == len(set.union(*sets))
            bound = 4 * span - MISSING // len(sets)
            assert bound >= keep
            print(
                "block, length, disjoint starts, minimum available rows",
                b,
                length,
                list(indices),
                bound,
            )


def verify_labels():
    for b in NEAR:
        labels = {
            i
            for i in complete(65, 109)
            if 64 * b <= 3 * position(i)[1]
            and 3 * (position(i)[1] + 10) + 1 < 64 * (b + 1)
        }
        assert len(labels) > MISSING
        print("response block and eligible labels", b, len(labels))
    for b in range(23, 29):
        first = 8 * b - 124
        vals = complete(max(66, first + 1), first + 8)
        assert len(vals) > MISSING
        print("product block and eligible labels", b, len(vals))
    for b in (14, 15):
        start = 32 * (b - 12)
        aligned = {
            i
            for i in complete(max(start, 65), min(start + 32, 109))
            if position(i)[1] % 8 == 0
        }
        assert len(aligned) > MISSING
        for i in aligned:
            r, j = position(i)
            assert i % 8 == 0 and j <= 240 and 0 <= 2 * (r - start) < 64
        print("opening block and eligible aligned labels", b, len(aligned))
    discard = {64 * a + j for a in range(4) for j in range(12, 22)}
    sets = []
    for r in range(66, 109):
        labels = {
            i
            for i in complete(r, r + 1)
            if discard.isdisjoint(range(position(i)[1], position(i)[1] + 11))
        }
        sets.append(labels)
    minimum = min(map(len, sets))
    assert sum(map(len, sets)) == len(set.union(*sets))
    assert len(sets) - MISSING // minimum >= 42
    print(
        "mask rows, minimum eligible labels, surviving rows",
        len(sets),
        minimum,
        len(sets) - MISSING // minimum,
    )


def high():
    lengths = [
        sum(256 * 108 <= 16768 + 11 * i + j < 256 * 109 for j in range(11))
        for i in NATIVE
    ]
    present = [x for x in lengths if x]
    assert len(present) > MISSING and min(present) >= 4
    print("row 108, label count and minimum intersection", len(present), min(present))
    native = 8**4096 * F(2**32, Q) ** 2048 * F(1, 4) ** (4 * 2048)
    bits = 2 * 2 ** (31 + 3 * 2048) * F(2, Q) ** 256
    threshold = 2700
    for h in range(8695):
        r = 2048 - (8694 - h) // 4
        if h <= threshold:
            assert 32 * 1024 >= 4096 + 4 * h + 2500
        else:
            assert r > 0 and 32 * r >= 4096 + 4 * h + 2500
    price = F(2**32, Q) ** 2048 * F(1, 2**2500)
    risk = F(1000421, 10**6) * (F(1, 2**8190) + native + bits + 6 * price)
    assert risk < F(1, 2**1759)
    print("all six high outputs, both half comparisons, selected loss below 2^-1759")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_windows()
    verify_labels()
    high()
