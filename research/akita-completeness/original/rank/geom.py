from windows import cells, plans

assert __debug__


def regions():
    for g in range(16):
        A, J, cases = plans(g)
        O = {(b, a) for b in (12, 13, 14) for a in A.get(b, [])}
        yield g, "J", J, set(), set()
        if O:
            yield g, "opening", set(), J, O
        for case, b, a, W, F, C in cases:
            isz = case == "z"
            yield g, (case, b, a), W, F | J, O if isz else set()
            if isz:
                for case0, b0, a0, W0, F0, C0 in cases:
                    if case0 == "z" and b0 < b:
                        yield g, ("prior", b, a, b0, a0), W0, F0 | W | F | J, O


def region(W, F):
    return cells(32, 254) - W - F - {192, 193}


if __name__ == "__main__":
    data = []
    for g, row, W, F, O in regions():
        R = region(W, F)
        if W & F:
            print("conflict", g, row, W & F)
        lo = sum(1 for j in R if j < 126 and j % 2 == 1)
        hi = sum(1 for j in R if j >= 130 and j % 2 == 1)
        data.append((len(R), lo, hi, g, row, len(O)))
    for i in range(3):
        print(i, sorted(data, key=lambda r: r[i])[:7])
    print(len(data))
from fractions import Fraction as Fr


def loss(n):
    return Fr(1, 2**n)


def geometry():
    rec = list(regions())
    assert len(rec) == 141
    for g, row, W, F, O in rec:
        assert not W & F
        R = region(W, F)
        assert len(R) >= 162 and not R & {192, 193}
        low = {j for j in R if j < 126 and j % 2}
        high = {j for j in R if j >= 130 and j % 2}
        assert len(low) >= 21 and len(high) >= 39
        assert len(O) <= 4 and all((a in range(4) and b in range(12, 15)) for b, a in O)
        assert not (W & {192, 193}) or not O
        if any(j % 2 == 0 for j in W):
            assert row[0:2] == ("raw", 15)
            assert not W & cells(32, 92)
            assert cells(230, 252) <= R
            for t in range(3):
                n = len([i for i in R if (256 * t + i) % 6 == 0])
                assert n > 25
        for i in range(8):
            tops = sum(((96 * 256 + j - 16768) * 8 + i) % 11 == 10 for j in R)
            assert tops <= 21
        for u in range(65, 110):
            if u == 96:
                continue
            forbidden = {2 * u, 2 * u + 1} | {
                64 * a + 2 * (u - 32 * (b - 12)) + s
                for b, a in O
                if 32 * (b - 12) <= u < 32 * (b - 11)
                for s in (0, 1)
            }
            assert len(forbidden) <= 6
            if u == 65:
                assert len(forbidden & high) <= 3
            if u == 109:
                assert not forbidden & low
    for b in range(65, 110):
        for j in range(32, 254):
            if (b == 65 and j < 130) or (b == 109 and j >= 126):
                continue
            for i in range(8):
                h = ((b * 256 + j - 16768) * 8 + i) // 11
                assert (h * 11) // 8 + 16768 >= max(16768, b * 256)
                assert (h * 11 + 10) // 8 + 16768 < min(28032, 256 * (b + 1))
    assert 162 - 16 - 56 >= 88 and 162 - (30 + 2 * 26) - 20 - 23 >= 36
    assert 162 - 36 - 6 - 56 - 43 >= 21
    for a in [1024, 2048]:
        for n, c in [(20, 0), (20, 2048), (21, 0)]:
            assert 2 * (n * a - 1023 - c) - 32 * a >= 2048
        for n, c in [(36, 0), (21, 2048), (57, 0)]:
            assert 2 * (n * a - 1023 - 9 * 88 - c) - 32 * a >= 2048
    assert (88 - 21) * 8 + 21 * 6 >= 660
    assert (36 - 21) * 8 + 21 * 6 == 246
    old = 141 * 44 * 3 * (2**222) * (1 + 9 * 4 * 2 ** (32 * 17)) * loss(2048)
    formal = 141 * 4096 * 4 * (loss(188) / (1 - loss(156)) + loss(212) / (1 - loss(18)))
    assert old < loss(1240)
    assert 2 * (old + formal + 4 * 24 * loss(384)) < loss(164)
    print("additional rank cost", float(2 * (old + formal + 4 * 24 * loss(384))))


if __name__ == "__main__":
    geometry()


def full_openings():
    for g, row, W, F, O in regions():
        R = region(W, F)
        assert len(R & set(range(92, 254, 2))) - 29 >= 36
        assert all(sum((256 * t + j) % 6 == 0 for j in R) >= 29 for t in range(3))
    assert 162 - 56 >= 96
    assert (96 - 21) * 8 + 21 * 6 - 8 * 8 >= 660
    assert 2 * (21 * 1024 - 1023 - 2048 - 96 * 9) - 32768 >= 2048
    assert 2 * 141 * 24 * loss(256) < loss(241)


if __name__ == "__main__":
    full_openings()
