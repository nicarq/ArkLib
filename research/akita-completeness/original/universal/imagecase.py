from fractions import Fraction

import spectralbase
from reach import UNIT, U, digit, q, rows, v


def check_second(raw, op, hs):
    hi = 7 * sum(16**i for i in range(8))
    assert hi == 2004318071 and hi < q // 2
    a = -hi * pow(8, -1, q) % q
    assert a == 1360072940
    pairs = [(p, p + 66) for p in (45, 46, 47)]
    positive = [
        259,
        258,
        257,
        323,
        322,
        321,
        387,
        386,
        388,
        454,
        450,
        449,
        515,
        514,
        513,
        579,
        578,
        577,
    ]
    pairs += list(zip(positive, range(1409, 1427)))
    assert len({1536} | {k for pair in pairs for k in pair}) == 43
    changes = {}
    for p, n in pairs:
        assert 0 < p < n < 2560
        assert rows(p) == rows(n) == (-4, -4)
        for j in (p, n):
            assert 8 * j >= 11264 or (8 * j) % 88 != 0
        assert p >= 256 or n < 256
        if p < 256:
            for t in range(60):
                assert v(t, p) == v(t, n)
            for t in range(65, 110):

                def packet(c, t=t):
                    shift = 256 * t + c - 16768
                    return 0 <= shift < 11 * 1024 and shift % 11 == 0

                assert packet(p) == packet(n)
        changes[p] = a
        changes[n] = q - a

    e = [0] * 5904
    z = [0] * 512
    for t in range(30):
        for b in range(10):
            value = 0
            for p, scalar in changes.items():
                if p // 64 != b:
                    continue
                cell = 1024 * t + 16 * (p % 64)
                vector = raw[128 * cell : 128 * (cell + 1)]
                assert len(set(vector)) == 1
                value += scalar * int.from_bytes(vector[:1], "little", signed=True)
            sign = 0 if b in (2, 3) or t >= 12 else -1 if b == 1 else 1
            assert (value * (1 if t < 9 else 4) - sign * hi) % q == 0
            x = value % q
            if x > hi:
                x -= q
            assert hi - q < x <= hi
            for i in range(8):
                index = 3312 + 8 * (10 * t + b) + i
                e[index] = 224 * digit(x, 16, i) ** 2
                z[index % 512] += e[index]

    base = spectralbase.base(e, op, hs)
    center = Fraction(sum(U[(v + 28672 + 9632 + 49) // 50] for v in z), 512 * UNIT)
    print("Second setup B", base, float(base))
    print("Center cost", center, float(center))
    assert base < Fraction(370, 1000)
    assert center > 1
    assert base == Fraction(3792905183, 20480000000)
    assert center == Fraction(26941553359, 25600000000)
    assert 2 * 224 * 4 + 32 * 245 == 9632
    assert 245 == 2 * 122 + 1
