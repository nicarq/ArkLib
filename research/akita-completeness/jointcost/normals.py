from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, comb
from pathlib import Path
from sys import path

ROOT = Path(__file__).resolve().parents[1]
path.insert(0, str(ROOT / "middlecost"))
from full_control import rank
from project import PQ, K, Q, roots

if not __debug__:
    raise RuntimeError("Enable assertions.")


def pack(v):
    u = [0] * 128
    for k in range(16):
        u[k] = v[4 * k]
        u[k + 64] = v[4 * k + 64]
        for j in (1, 2, 3):
            a, b = v[4 * k + j], v[64 + 4 * k + 4 - j]
            u[16 * j + k] = a + b
            u[64 + 16 * (4 - j) + k] = b - a
    return u


def e1(u):
    return [
        u[i - 16] * (1 if i >= 16 else -1) + u[(i + 16) % 128] * (1 if i < 112 else -1)
        for i in range(128)
    ]


def slots():
    full = [pack([int(i == j) for i in range(128)]) for j in range(128)]
    assert rank(full) == 128
    assert max(sum(map(abs, x)) for x in zip(*full)) == 2
    for odd, w in enumerate((2, 3)):
        a = [e1(row) if odd else row for row in full[::2]]
        assert rank(a) == 64
        for k, v in enumerate(zip(*a)):
            size = sum(map(abs, v))
            assert size <= w and bool(size) == (k // 16 % 2 == odd)
    print("ranks and maximal logical counts", 128, 64, 64, 2, 2, 3)


def t0_digits():
    rows = (93, 75, 79, 72, 87, 69, 95, 88, 81, 74, 89)
    for u, r in enumerate(rows):
        i, v = divmod(256 * r - 16768, 11)
        assert v == u and (i**3 + i) % 1031 >= 516
    digits = set()
    for j in range(128):
        words = set()
        for u, l in product(range(11), range(4)):
            address = 2048 * u + 16 * j + l
            a, t = divmod(address, 256)
            g, d = divmod(a, 11)
            w = g * 256 + t
            assert 0 <= w < 2048 and (w, d) not in digits
            words.add(w)
            digits.add((w, d))
        assert len(words) == 32
    assert len(digits) == 128 * 44
    print("block 14 target digits, words, distinct entries", 44, 32, len(digits))


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum(
        (-1) ** i * x * det([r[:i] + r[i + 1 :] for r in a[1:]])
        for i, x in enumerate(a[0])
    )


@cache
def volumes():
    d = [1]
    for r in range(1, 4):
        corners = [(1, *z) for z in product(range(2), repeat=r)]
        d.append(max(abs(det(list(c))) for c in combinations(corners, r + 1)))
    assert d == [1, 1, 1, 2]
    return d


def count(n, w):
    width = 15 * w
    h = max(d * width**r for r, d in enumerate(volumes()))
    assert h == 2 * width**3 and h < Q
    return comb(n, 4) * ((2 * h + 1) ** 4 - 1) // 2


def failure():
    tests = 2 * (count(64, 2) + count(64, 3)) + count(128, 2)
    assert tests == 12027839496348776880356640000
    setup = 8 * comb(128, 4) * F(5 * 8**10, Q) ** 32 * F(1, 5**33)
    return F(172, 10**17) + PQ * (F(12 * tests, Q**4) + setup + F(218, 2**289))


def fee():
    value = ceil(K * failure() * 10**9)
    assert value == 6
    return value


if __name__ == "__main__":
    roots()
    slots()
    t0_digits()
    print("cube determinants", volumes())
    print("tests per projection", count(64, 2), count(64, 3), count(128, 2))
    print("selected exception per 10^15, response ppb", ceil(10**15 * failure()), fee())
