from math import comb, log

from e4 import bigexp
from law import F, Q, rec, rr

from terminal import explow

assert __debug__


def controls():
    for r in range(16, 30):
        start = 512 if r in range(23, 29) else 0
        for k in range(80 + start, 168 + start):
            index = (1024 * r + k - 16 * 1024 + 64) // 128 + 4
            assert 4 <= index <= 109 and not 60 <= index <= 64
            assert ((3 * k) % 512) >= 240 and (3 * k) % 512 + 2 < 512
    for k in range(1024):
        j = {(3 * k + i) % 512 // 8 for i in range(3)}
        assert len(j) <= 2
    assert (
        max(
            len({(512 * r + j) // 3 for r in range(6) for j in range(8 * i, 8 * i + 8)})
            for i in range(64)
        )
        <= 20
    )


def score():
    x = tuple(int(80 <= 2 * int(f"{i:07b}"[::-1], 2) < 168) for i in range(128))
    err = (Q - 1) * F(Q - 1, Q - 2) ** 10 * rec(x, 1, 16)
    print("ordinary", -log(float(err)) / log(2))
    assert err < F(1, 2**163)
    err = err * 2**15
    for a in range(10):
        for v in [0, 1]:
            if a == 8 and not v:
                z, n = 96, 32
            elif a in (6, 7) and v:
                z, n = 448, 64
            else:
                z, n = 256, 64
            ks = []
            for h in range(2):
                base = (512 * v + [256, 448][h]) if a == 9 else 512 * h + z
                face = {k for k in range(base, base + n) if (k >> a) & 1 == v}
                assert len(face) >= 32 and base % n == 0
                assert all(240 <= 3 * k % 512 <= 509 for k in face)
                ks.append(face)
            assert not ks[0] & ks[1]
            err += (
                sum(
                    (Q - 1) * F(Q - 1, Q - 2) ** 10 * rec((1,) * len(x), 1, 16)
                    for x in ks
                )
                * 2**15
                / Q
            )
    err += F(4 * comb(10, 2), Q**2)
    assert err < F(1, 2**147)
    assert (1 + F(1, 2**15)) ** (14 * 32) * rr ** (14 * 128) < F(1015, 1000)


def constants():
    D = 4 * 31**2
    for s in (97, 108):
        t = F(3 * s, 10**9)
        tau = F(85, 4)
        c = 1 / (1 - 2 * t * tau * D)
        fixed = F(s, 10**9) * tau * 12152 * (1 + t * tau * D * c)
        assert c < F(1056, 1000)
        assert bigexp(fixed * 112) * 1015 < explow(F(13, 4)) * 1000
        print(s, float(c), float(fixed), float(112 * fixed))


if __name__ == "__main__":
    controls()
    score()
    constants()
