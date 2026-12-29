from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
eta = F(2**32, q)


def copies(J, B=range(8)):
    return {512 * b + j for b in B for j in J}


def first():
    J = range(64, 109)
    K = [(512 * r + j) // 3 for j in J for r in range(6) if (512 * r + j) % 3 == 0]
    assert len(set(K)) == 90
    Z = copies(range(64, 111))
    H = {1024 * b + c for b in range(4) for c in K}
    G = {8 * 24 + j + p for j in range(8) for p in (0, 240)}
    for c in K:
        y = 24 * 1024 + c - 15808
        assert 65 * 128 <= y < 110 * 128
        d = y - (55 if y < 82 * 128 else 82) * 128
        G.update((d, d ^ 1))
    assert copies(J).isdisjoint(H | G)
    Q = set(range(64, 4096)) - Z - H - G
    assert len(Q) == 3207
    bad = F(0)
    for h in range(1, 4):
        d = 128 * 8 * 2 * h
        for _ in range(12):
            d = d * 2 // 3
        assert d <= 16 * h
        bad += comb(3, h) * (F(72, 2**320) + F(q**d, 2 ** (3 * h * 320)))
    assert 4096 * 2 * bad < F(1, 2**295)
    print("response", len(Q), "2^-295")


def second():
    for r in range(16, 23):
        W = {8 * (10 * i + 4 - 162) + j for i in range(16, 23) for j in range(8)}
        P = {8 * (10 * r + 4 - 162) + j for j in range(8)}
        assert len(W) == 56 and P <= W <= set(range(512))
        B = range(int(r == 16), 8)
        R = set(range(64, 4096)) - copies(W)
        assert copies(P, B) <= set(range(64, 4096))
        assert len(R) == 3592
        assert (128 * len(B)) // 2**7 <= 8
    assert eta**128 < 2
    assert 2 * (F(7, 2**512) + F(q**8, 2**512)) < F(1, 2**254)
    assert 128 + 511 < 1024
    print("row9", len(R), "2^-254")


def ex(x):
    assert 0 <= x <= 200
    return (1 - x / 16384) ** (-16384)


def extra():
    t = F(4, 1000)

    def loggrid(x):
        def expceil(a):
            return F(-((-ex(a) * 10**9) // 1), 10**9)

        return (
            (sum(expceil(x * i * i) for i in range(-16, 16)) / 32) ** 6
            * (1 + 2 * expceil(x) + expceil(4 * x))
            / 4
        )

    limit = 175000
    cost = eta**128 * loggrid(t) ** 32 * loggrid(2 * t) ** 96
    assert cost * 2**151 < (1 + t * limit / 2**17) ** (2**17)
    assert 48 * 512 > 4096 + 2 * 1024
    assert F(limit - 115248) * 1024 < 58 * 38528 * F(217, 4)
    print("single 175000 tail 2^-150; credit strictly covers")


if __name__ == "__main__":
    first()
    second()
    extra()
