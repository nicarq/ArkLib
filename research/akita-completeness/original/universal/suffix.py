from fractions import Fraction as F

from extraction import level0, q

assert __debug__

D = 2048
rho = F(2**32, q)


def layout():
    lengths = [12288, 3520, 14080, 32, 128, 64, 16, 256, 64, 8, 8, 32, 32, 4, 4]
    s = 0
    offsets = []
    for w in lengths:
        offsets.append((s, s + w))
        s += w
    print(offsets)
    assert s == 30536
    for j in range(512):
        suffix = [j + 512 * i for i in range(60) if 29888 <= j + 512 * i < s]
        assert 1 <= len(suffix) <= 2
        if 352 <= j < 416:
            assert suffix == [30048 + j - 352]
            assert (suffix[0] - 30048) // 16 == (j - 352) // 16
        if 416 <= j < 432:
            assert suffix == [30112 + j - 416]
        if 224 <= j < 352:
            assert suffix[0] == 29920 + j - 224
    assert 128 * D + 256 * 11 > 129 * D
    assert 128 * D + 256 * 11 + 2048 * 11 <= 141 * D
    assert 128 * D + 256 * 11 + 2048 * 11 > 140 * D
    assert 8 * 2048 == 64 * 256
    assert 55 + 80 // 8 == 65 and 82 + 215 // 8 == 108
    assert 55 + 215 // 8 == 81
    print("raw layout ok")


def window(t):
    if t == 65:
        return set(range(141, 218)) | set(range(220, 254))
    if t == 109:
        return set(range(34, 126))
    return set(range(32, 254)) - set(range(129, 141)) - {218, 219, 2 * t, 2 * t + 1}


def checkwindows():
    for t in range(65, 110):
        c = window(t)
        assert c.isdisjoint({218, 219, 2 * t, 2 * t + 1}) and c.isdisjoint(
            range(129, 141)
        )
        x = (256 * t - 16768) * 8
        for i in c:
            assert 32 <= i < 256
            assert (x + 8 * i) // 11 * 11 >= max(0, x)
            assert ((x + 8 * i + 7) // 11 + 1) * 11 <= min(x + 2048, 8 * 11264)
        prior = 65 if t == 65 else 66 if t == 109 else 109
        assert len(c) - prior >= 26
        assert 2 * ((len(c) - prior) * 1024 - 1533) - 32 * 1024 > 16000
    assert len(window(66)) == 208
    print("windows ok")


def raw():
    assert 2 * (1152 * 8 - 511) - 32 * 9 >= 16000
    assert 2 * (1152 * 8 * 256 - 511) - 32 * 8 * 511 >= 16000
    assert 255 * 2 * 2 + 2 <= 2048
    assert 2 * (8 * 26 * 128 - 511 - 768 - 128) > 32 * 512 + 16000
    assert 4 * (8 * 26 * 128 - 511 - 768 - 128) > 32 * 512 + 16000
    assert 255 * 2 * 2 + 2 < 2048
    for r in range(1, 128):
        rank = 8 * 26 * r - 511
        if r <= 2:
            rank = 8 * 136 * r - (110 * 2048 + 511) // (256 // r)
        assert 4 * rank - 32 * r > 300
    assert 2 * 256 * D * 99 < 2**32
    assert 127 * 2 * F(1, 2**300) < F(1, 2**292)
    print("outer ok")


def anchor():
    n = len(window(66))
    assert pow(q, 4, 16) == 1 and pow(q, 2, 16) != 1
    assert 2047 - 128 > 2 * 21
    assert q > 2**31
    a = b = F()
    for r in range(1, 2049):
        if r <= 21:
            rank = n * r - (109 * 256 + 1279) // (256 // r)
            cost = 2 * rank - 32 * (r - 1)
            a += F(4, 2**cost)
        else:
            rank = (n - 109) * r - 1279
            cost = 2 * rank - 32 * (2 * r - 1)
            b += F(4, 2**cost)
    assert a < F(1, 2**187)
    assert b < F(1, 2**191)
    assert 2 * 16 * 4096 * (a + b) < F(1, 2**169)
    print("anchor ok")


if __name__ == "__main__":
    level0()
    layout()
    checkwindows()
    raw()
    anchor()
