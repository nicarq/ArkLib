from fractions import Fraction as Q
from math import comb, log2

assert __debug__

D = 2048
MODULUS = 2**32 - 99
BLOCK = 1016
SLOTS = (310, 335, 2352, 2368, 2480, 2496)
ROWS = {7, 55, 58, 109}


def locations():
    assert len({p // 5 for p in SLOTS}) == len(SLOTS)
    assert all(1 <= p // 5 < 512 and 4 * 128 ** (p % 5) < MODULUS // 2 for p in SLOTS)
    assert [divmod(6 * p, 256) for p in SLOTS] == [
        (7, 68),
        (7, 218),
        (55, 32),
        (55, 128),
        (58, 32),
        (58, 128),
    ]
    assert 51 * 4 < 112347 and 4 * 31 * 4 < 1911
    intervals = []
    for p in SLOTS:
        intervals.append(("Z", 6 * p * D, (6 * p + 6) * D))
    start = 2560 * 6 + 1024 * 256 * 11 // D
    assert start == 16768
    assert divmod(start + 11 * BLOCK, 256) == (109, 40)
    intervals.append(("T", (start + 11 * BLOCK) * D, (start + 11 * BLOCK + 11) * D))
    s = (start + 1024 * 11) * D + 256 * 11
    intervals.append(("A", s, s + D * 11))
    s += D * 11
    a = BLOCK // 128
    intervals.append(("B", s + a * 256 * 11, s + (a + 1) * 256 * 11))
    s += 9 * 256 * 11
    for i in range(32):
        intervals.append(("bits", s + 256 * a, s + 256 * (a + 1)))
        s += D
    s += 32 * 256
    intervals.append(("Bq", s, s + 128 * 11))
    s += 2 * 128 * 11
    intervals.append(("bits2", s, s + 128 * 32))
    s += 2 * 128 * 32
    intervals.append(("Bq2", s, s + 64 * 11))
    s += 2 * 64 * 11
    assert s == 57546368
    assert {j // (256 * D) for _, x, z in intervals for j in (x, z - 1)} == ROWS
    uses = {}
    for t in ROWS:
        for c in range(256):
            i = (256 * t + c) * D
            for name, x, y in intervals:
                if x < i + D and y > i:
                    uses.setdefault(c, []).append(
                        (t, name, max(x - i, 0), min(y - i, D))
                    )
    for c in (68, 218):
        assert uses[c] == [(7, "Z", 0, D)]
    assert {3 * c * 16 // 1024 for c in (68, 218)} == {3, 10}
    assert (BLOCK % 128) * 11 == 1320
    assert not set(SLOTS).intersection(range(40, 51))
    assert 2048 * 32 <= 40 * D
    return uses


def addresses(indices):
    from cellorigin import pieces

    uses = locations()
    origin = list(pieces())
    for i in indices:
        assert i in {2, 3, 10, 11}
        reads = {}
        for p in (i, i + 512):
            for r in range(30):
                kind, c, h, j = origin[1024 * r + p]
                if kind in ("O", "T"):
                    assert c not in ROWS
                elif kind == "bitsB":
                    assert c % 8 // 2 == 1
                    assert not ROWS.intersection(range(110 // 4, 220 // 4))
                else:
                    assert kind == "Z" and j == i
                    if c in uses:
                        reads[p - i, r, c, h] = sorted(uses[c])
        assert reads == {
            (0, 6, 128, 0): [(55, "Z", 0, D), (58, "Z", 0, D)],
            (512, 1, 32, 0): [(55, "Z", 0, D), (58, "Z", 0, D)],
            (0, 2, 42, 2): [(109, "T", 0, D)],
            (512, 6, 138, 2): [(109, "A", 0, D)],
            (512, 7, 160, 0): [(109, "bits", 1280, 1536)],
            (0, 8, 170, 2): [(109, "bits", 1280, 1536)],
            (512, 8, 181, 1): [(109, "bits", 1280, 1536)],
            (0, 9, 192, 0): [(109, "bits2", 0, 256)],
        }
    assert [j for j in range(300) if (30 + j) % 64 == 30 // 8] == [
        37,
        101,
        165,
        229,
        293,
    ]
    assert 30 // 8 == 3 and 160 + (30 // 8 + 2) % 64 == 165
    for t, r in ((7, 16), (55, 22), (109, 29)):
        assert all((15808 + t * 128 + i) // 1024 == r for i in range(128))


def pack_test():
    for code in range(16):
        v = [(code >> i) & 1 for i in range(4)]
        v += [1 - x for x in v]
        assert all(v[(i + 4) % 8] == 1 - v[i] for i in range(8))
    for code in range(16):
        u = [2 * ((code >> i) & 1) for i in range(4)]
        u += [2 - x for x in u]
        x = [-4 * (2 if j % 4 == 0 else u[j // 16]) for j in range(128)]
        for i in range(128):
            off = 4 * (i % 16)
            j = i // 16 % 4
            if j == 0:
                y = x[off + (i // 64) * 64]
            elif i < 64:
                y = x[off + j] + x[off + 64 + 4 - j]
            else:
                y = x[off + 64 + j] - x[off + 4 - j]
            assert y % 16 == 8
    assert sum(64 * (1 + (j % 4 != 0)) for j in range(128)) == 14336


def prefix(indices):
    addresses(indices)
    selected = {t for i in indices for t in range(8 * i, 8 * i + 8)}
    starts = {t for t in selected if t - 1 not in selected}
    internal = selected - starts
    assert all(t < 126 for t in selected)
    k = len(internal)
    assert comb(126, 31) <= 2**98
    match = sum(comb(k, j) * comb(126 - k, 31 - j) ** 2 for j in range(k + 1))
    probability = Q(match, 2 ** (196 + 4 + len(starts)))
    available = [
        t
        for t in range(126)
        if all(
            ((16 * t + h + j) % D) // 128 not in indices
            for h in (0, 1280)
            for j in range(256)
        )
    ]
    probability *= Q(comb(len(available), 31), 2**98)
    assert -31 * 4 >= -136 and 4 * 29 < 120
    probability *= 1 - Q(2 * 128 * len(indices) * 32, 2**31)
    if indices == (10,):
        assert k == 7 and len(available) == 82
        assert probability > Q(1, 2**34)
    return probability - Q(4, MODULUS**D) - Q(1, 2**136)


def check():
    pack_test()
    good = Q(995, 1000)
    weight = Q(8, 2**160) + Q(512, 2**173)
    assert Q(1, 2**160) / weight == Q(16, 129)
    assert Q(16, 129) * Q(32, 33) ** 64 * (1 - Q(1, 2**136)) > Q(1, 128)
    for indices, large, p, bits in (
        ((10,), True, 8, 383),
        ((10,), True, 2, 59),
        ((10,), False, 8, 121),
        ((2, 3), False, 8, 270),
        ((2, 3, 10), False, 2, 14),
        ((2, 3, 10), False, 8, 400),
    ):
        k = len(indices)
        assert 1 <= k <= 12 and all(3 * i < 64 for i in indices)
        if large:
            assert k == 1
            a = Q(1, 2**173) / weight
            r, z = Q(1006, 1000), 22400
        else:
            a = Q(1, 2**160) * Q(1, 6) ** k * Q(5, 6) ** (64 - k) / weight
            r, z = Q(1002, 1000), 21000
        mass = prefix(indices)
        price = mass * a * good**p * r ** (p * k * (28672 - z))
        print(indices, large, p, -log2(float(mass)), log2(float(price)), flush=True)
        assert price > 2**bits


if __name__ == "__main__":
    check()
