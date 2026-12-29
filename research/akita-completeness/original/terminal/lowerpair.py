import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))
sys.path.append(str(Path(__file__).resolve().parents[1] / "universal"))
import tilejoint as tj
from certificate import P, cos_range
from law import Q, rec, rr
from signedlag import charge

assert __debug__
unit = 10**12


def up(x):
    return F(ceil(unit * x), unit)


def down(x):
    return -up(-x)


@cache
def wave(n):
    return tuple(F(i, P) for i in cos_range(64 - n, 256))


@cache
def digit(n):
    n = min(n % 256, -n % 256)
    if n == 0:
        return (F(1), F(1))
    if n % 16 == 0:
        return (F(0), F(0))
    a, b = tuple(F(i, P) for i in cos_range(128 - n, 512))
    c, d = wave((8 * n) % 128)
    return down(c / (16 * b)), up(d / (16 * a))


def tiles():
    E = tj.products([26, 27])
    assert {(6, 0), (6, 1), (25, 2), (25, 3)} == E
    assert tj.free_rows(E) == {24, 26, 27, 28}
    a = tj.PRELIM + 128 * len(E)
    w = [tj.raw_window(E, i) for i in range(66, 109)]
    p = min(map(len, w)) - 109
    h = max(map(len, w)) - 109
    assert (a, p, h) == (2811, 41, 44)
    assert tj.reduced(p, a, 0) > 16000 and 2 * (p * 1023 - a) - 32 * 1025 > 16000
    assert tj.test(p, a, 0, 2, h) >= 218
    r = tj.rank(h + 42, a, 1)
    assert r == 65
    miss = F(comb(8, 2) * comb(38, 31), 2**98)
    one = 4 * (2**32 * F(33, 256) ** r + miss * F(1, 2 ** tj.margin(h + 42, a, 1, 0)))
    for s in (2, 3):
        W, D = tj.slice_window(E, s)
        assert not D and len(W) == (92 if s == 2 else 196)
        for rank in range(1, 257):
            need = 32 * rank + 64
            m = min(tj.rank(8 * (len(W) - 67), a, rank), 2047 + need)
            if s == 2 and 2 <= rank <= 5:
                m = min(m, need + 71)
            t = (m - need) // 2 + 1 if m < 2047 + need else 2048
            assert t > 1 and tj.test(p, a, m, t) - 32 * (rank + 1) > 580, (
                s,
                rank,
                m,
                t,
            )
    terms = 2048 * 43 * 16
    two = F(terms, 2**218)
    sketch = F(2 * 256 * 2 * terms, 2**580)
    late = F(256 * 16, 2**256)
    total = 2 * (F(1, 2**181) + 3 * (one + two + sketch + late))
    assert total < F(1, 2**149), float(total * 2**149)
    print("Two tiles", float(total * 2**149))


def release():
    assert F("4.8") * F(".014163") * (30 + F(31 * 30, 256)) < 4 * F(".69")
    for axis in range(-1, 10):
        for v in (0, 1):
            offset = 96 if axis == 6 and v else 160 if axis == 7 and v else 0
            alt = {
                256 * q + offset + t
                for q in range(4)
                for t in range(32 if offset else 64)
            }
            assert all(
                (3 * k + d) % 512 not in range(208, 224) for k in alt for d in range(3)
            )
            face = {k for k in alt if axis < 0 or k >> axis & 1 == v}
            for j in (0, 1):
                A = {k for k in face if k >> (8 if axis == 9 else 9) & 1 == j}
                free = [i for i in range(10) if len({k >> i & 1 for k in A}) == 2]
                assert len(A) == 2 ** len(free) and len(A) in {64, 128}
                assert axis >= 0 or len(A) == 128
    for j in range(208, 224):
        rows = [divmod(512 * r + j, 3) for r in range(6)]
        assert len({k for k, d in rows}) == 6
        assert [r for r, (k, d) in enumerate(rows) if d == 0] == [j % 3, j % 3 + 3]

    def error(n):
        return (Q - 1) * F(Q - 1, Q - 2) ** 10 * rec((1,) * n, 1, 12)

    discard = 4 * comb(10, 2) / F(Q**2) + 512 * 128 * 2**22 * (
        error(128) + 20 * error(64) / Q
    )
    assert discard < F(1, 2**175)
    assert (1 + F(1, 2**22)) ** 64 * rr**256 < 1 + F(1, 40000)
    print("Opening loss", float(discard * 2**175))


@cache
def chance(n, m, k):
    if k < 0:
        return 0
    if n > 0:
        v = F(".638") ** 2
        return up(v * chance(n - 1, m, k) + (1 - v) * chance(n - 1, m, k - 1))
    if m > 0:
        v = F(".216") ** 2
        return up(v * chance(n, m - 1, k) + (1 - v) * chance(n, m - 1, k - 1))
    return 1


@cache
def norm(n, m, k):
    from math import isqrt

    return (
        F(isqrt((3 * chance(n, m, 2 - k) * unit**2) // 1) + 1, unit)
        * (1, F(".6"), F(".15"))[k]
    )


def price(i):
    return max(
        norm(2 * a - 2 * x, y, x + q)
        for a in range(1, i + 1)
        for x in range(min(2, a) + 1)
        for q in range(3 - x)
        if (y := max(0, i - a - 2 * q)) <= 2 * a - 2 * x
    )


bounds = {7: 385, 6: 585, 5: 855}


def lag():
    assert digit(8)[1] < F(".638")
    assert max(digit(8 * h)[1] for h in range(3, 16, 2)) < F(".216")
    assert F(8, 31) ** 2 < 3 * F(".15") ** 2
    assert F(16, 31) + F(32, 31**2) < 3 * F(".6") ** 2
    V = F(31 * 85, 4)
    assert F(4, V) < F(".08") ** 2
    assert F(341, 4) + 210 * 50 * F(".655") ** 31 < F("85.3")
    for d, K in bounds.items():
        v = (
            F("85.3")
            + 127 * (37**2 * 50 * F(".655") ** 31 + 22**2 * 50 * F(".433") ** 31)
            + 32 * 2 * F(".08")
        )
        v += F(3, 4) + 127 * F(1, 4) * 2 / V
        v += 83 * charge(d, price)
        print("Projection", d, float(2 * v))
        assert 2 * v < K


if __name__ == "__main__":
    tiles()
    release()
    lag()
