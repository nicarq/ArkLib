from fractions import Fraction as Q
from math import ceil
from functools import cache
from projection import packet

C0 = Q(246, 1000)
WT = 224
GROUPS = 64
FIELD = Q(5501, 1000)
BIT = Q(501, 1000)
assert Q(2427, 2048) * WT == Q(16989, 64)
assert Q(11, 2) * Q(2**32, 2**32 - 99) < FIELD
assert 4816 + Q(85, 2) * 224 * Q(7189, 10**9) < 4817


def fee(weighted):
    return (
        min(7168, ceil(weighted)),
        min(14336, ceil(weighted / 256 + 224 * Q(53, 256))),
        min(14336, ceil(weighted / 14400)),
    )


def source(a, scale):
    return fee(8 * C0 * 28 * a * scale)


def band(j):
    return int(j >= 80) + int(j >= 240) + int(j >= 272)


@cache
def first(s):
    return (
        [ceil(Q(sum(packet(i, d) for i in range(16)), 16)) for d in range(8)]
        if s
        else [14336] * 8
    )


class Layout:
    def __init__(self):
        self.g = [0] * GROUPS
        self.mark = set()

    def ordinary(self, slot, area):
        for d, x in enumerate(area):
            self.g[(3 * slot + d) % GROUPS] += x

    def add(self, start, size, cost):
        assert start % 16 == 0 and size % 16 == 0
        for i in range(start, start + size, 16):
            self.g[i // 16 % GROUPS] += cost

    def active(self, r):
        self.add(12288 + 32 * r, 32, 4817)
        self.add(15808 + 128 * r, 128, 4817)

    def strip(self, x, length, scale):
        assert x % 16 == length % 16 == 0
        while length > 0:
            size = min(length, 2048 - x % 2048)
            self.ordinary(x // 2048, source(size // 16, scale))
            x += size
            length -= size

    def slices(self, b, single):
        start = 2048 * 128
        if not single:
            self.strip(start, 256 * 11, 16)
            self.strip(start + 256 * 11, 2048 * 11, FIELD)
            self.strip(start + 50688 - 256 * 11, 256 * 11, FIELD)
        self.strip(start + 256 * (99 + 11 * b), 256 * 11, FIELD)
        for c in range(152 + (b + 6) // 8, 184 + (b + 6) // 8):
            self.ordinary(c, source(16, BIT))
        h = start + 50688 + 65536
        if not single:
            self.strip(h, 8192, BIT)
        self.strip(h + 8192, 1408, 16)
        if not single:
            self.strip(h + 8192 + 1408, 1408, 16)
        self.strip(h + 8192 + 2816, 4096, 1)
        if not single:
            self.strip(h + 8192 + 2816 + 4096, 4096, 1)
        self.strip(h + 8192 + 2816 + 8192, 704 if single else 1408, 16)
        self.active(109)
        self.mark.update(range(4, 12))
        self.add(192, 32, 4817)
        self.add(384, 48, 14336)
        self.add(432, 320, 224)
        self.add(752, 16, 14336)
        self.add(768, 64, 224)
        self.add(832, 16, 14336)

    def markrow(self, r):
        self.mark.update((28 + 8 * r + k) % 64 for k in range(8))

    def row(self, i, single):
        self.slices(i // 128, single)
        start = 16768 + 11 * i
        for k in range(start, start + 11):
            u = source(128, FIELD)
            self.ordinary(k, (4817, u[1], u[2]))
            self.mark.add(3 * k % 64)
            if k // 256 < 109:
                self.markrow(k // 256)
        for r in set(k // 256 for k in range(start, start + 11)):
            if r < 109:
                self.active(r)
        if not single:
            x = 11 * i
            self.strip(x * 256, 11 * 256, 16)
            for r in set(60 + k // 2048 for k in range(x, x + 11)):
                self.active(r)

    def col(self, t, single):
        rows = {6 * t // 256, (6 * t + (0 if single else 4)) // 256}
        if single:
            self.ordinary(6 * t, fee(8 * C0 * 71))
        else:
            for c in range(6 * t, 6 * t + 5):
                self.ordinary(c, source(128, 16))
        for r in rows:
            self.active(r)
        if len(rows) == 1:
            self.markrow(next(iter(rows)))
        if min(rows) < 27:
            self.add(352, 16, 4817)
        if max(rows) >= 27 and min(rows) < 55:
            self.add(368, 16, 4817)
        for d, x in enumerate(first(len(rows) == 1)):
            self.add(224 + d * 16, 16, x)


def extension(layout):
    return sum(layout.g) * 16, max(layout.g), len(layout.mark)


def main():
    print(
        "per logical response cell upper bounds",
        source(128, 16),
        source(16, BIT),
        fee(8 * C0 * 71),
        source(128, FIELD),
        first(True),
    )
    with open("shift.txt", "w") as f:
        for d, x in enumerate(first(True)):
            print(*[packet(i, d) - x for i in range(16)], file=f)
    for single in [True, False]:
        with open(("selector" if single else "whole") + ".lay", "w") as f:
            rows = []
            for i in range(1024):
                a = Layout()
                a.row(i, single)
                print(*a.g, *[int(k in a.mark) for k in range(64)], file=f)
                rows.append(extension(a))
            cols = []
            for t in range(2560):
                a = Layout()
                a.col(t, single)
                print(
                    *a.g,
                    *[int(k in a.mark) for k in range(64)],
                    int(single or 6 * t // 256 == (6 * t + 4) // 256),
                    file=f,
                )
                cols.append(extension(a))
            print(single, "energy row, column upper", max(rows), max(cols))


if __name__ == "__main__":
    main()
