import sys
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import CYL, MASS

assert __debug__

root = Path(__file__).resolve().parents[1]
q = 2**32 - 99
UNIT = 10**9
U = [
    int(row.split()[1])
    for row in (root / "l3" / "fourier.txt").read_text().splitlines()
]
assert len(U) == 2863 and U == sorted(U) and U[-1] == 512 * UNIT


def digit(x, b, j):
    for _ in range(j):
        x = (x + b // 2) // b
    return (x + b // 2) % b - b // 2


def pattern(i):
    return i % 4 == 0 or i % 128 >= 64


def packed(raw, i):
    h = 4 * (i % 16)
    j = i // 16 % 4
    if not j:
        return raw[h + 64 * (i // 64)]
    if i < 64:
        return raw[h + j] + raw[h + 68 - j]
    return raw[h + 64 + j] - raw[h + 4 - j]


def value(c):
    return 0 if not c else -4 if c < 192 else -1


def v(t, c):
    if (
        t >= 60
        or (256 * t + c) % 6 >= 2
        or (t in (0, 3) and c < 30)
        or (t in (36, 39) and c < 2)
    ):
        return 0
    return value(c)


def rows(p):
    t, c = divmod(6 * p, 256)
    assert c <= 254 and c % 2 == 0
    return v(t, c), v(t, c + 1)


def candidate_pair(n):
    signs = (1 << n) - 2
    assert signs < 1 << n
    return tuple(1 + (-1 if (signs >> i) & 1 else 1) for i in range(n))


@cache
def parity_input(i):
    return int(pattern((i + 96) % 2048))


@cache
def root_convolution(i):
    return sum(
        (1 if k <= 30 else 2)
        * (1 if 32 * k <= i else -1)
        * parity_input((i - 32 * k) % 2048)
        for k in range(41)
    )


@cache
def native_digits(pair, i):
    a, b = pair
    z = (a + 8 * b) * pattern(i)
    assert -36 <= z <= 0
    assert tuple(digit(z, 8, j) for j in range(6)) == (
        a * pattern(i),
        b * pattern(i),
        0,
        0,
        0,
        0,
    )
    active = int(a == -1)
    n, rem = divmod(z - active * root_convolution(i), 2)
    assert rem == 0 and abs(n) <= 30
    delta = int(i == 1)
    return (
        delta + active * parity_input(i),
        delta,
        *(
            delta + (1 if r < 4 else -1) * (n * (r + 1) // 8 - n * r // 8)
            for r in range(8)
        ),
    )


def verify_native():
    assert candidate_pair(41) == (2,) + (0,) * 40
    assert candidate_pair(31) == (2,) + (0,) * 30
    pairs = {rows(p) for p in range(2560)}
    assert all(rows(p) == (0, 0) for p in range(5))
    for pair in pairs:
        for i in range(2048):
            at_i = native_digits(pair, i)
            assert max(map(abs, at_i)) <= 5
            response = int(pair[0] == -1) * root_convolution(i)
            response += 2 * (sum(at_i[2:6]) - sum(at_i[6:]))
            assert response == (pair[0] + 8 * pair[1]) * pattern(i)
        assert all(
            any(coords)
            for coords in zip(*(native_digits(pair, i) for i in range(2048)))
        )
    assert all(native_digits((0, 0), 32 * i) == (0,) * 10 for i in range(64))
    assert sum(5 * 128**i for i in range(5)) < q // 2
    assert 2 + 8 * 2 + 503 * 2 == 1024
    print("Active native slots", 1024 * 2560)


def verify_setup():
    pivot = 1536
    assert 1408 <= pivot and rows(pivot) == (0, 0)
    assert all(
        native_digits(rows(pivot), i) == (int(i == 1),) * 10 for i in range(2048)
    )
    assert max(11264 * 256, 256 * 2048, 10 * 1024 * 128) <= 1408 * 2048
    assert {rows(p) for p in range(256, 2560)} == {rows(p) for p in range(2560)}
    early_support = [sum(v(t, c) != 0 for c in range(256)) for t in range(60)]
    late = {t: set() for t in range(65, 110)}
    for g in range(1024):
        t, c = divmod(16768 + 11 * g, 256)
        late[t].add(c)
    assert min(early_support) > max(map(len, late.values()))
    assert min(map(len, late.values())) >= 11
    assert not late[65] & late[109]
    assert late[65] | late[109] == late[76]
    assert late[87] == late[98]
    for t in range(66, 76):
        assert late[t] == late[t + 11] == late[t + 22] == late[t + 33]
    assert {65, 76, 87, 98, 109} | {
        t + 11 * r for t in range(66, 76) for r in range(4)
    } == set(late)


def l2_rows():
    verify_native()
    verify_setup()
    assert all(v(t, 0) == 0 for t in range(110))
    assert all(any(v(t, c) for c in range(256)) for t in range(60))
    assert all(
        v(t, c) == v(t + 3, c) for t in range(60) if t % 6 < 3 for c in range(256)
    )
    assert all(sum(v(t, c) for t in (6, 7, 8)) == value(c) for c in range(256))
    for t in range(65, 109):
        assert any(
            256 * t <= 16768 + 11 * g and 16779 + 11 * g <= 256 * (t + 1)
            for g in range(1024)
        )
    for a in range(8):
        assert len(range(a, 60, 8)) == 7 + (a < 4)
        assert sum(t % 8 == a for t in range(65, 109)) == 5 + (1 <= a <= 4)
    raw = bytearray(3908608)
    groups = [{} for _ in range(1024)]
    for c in range(256):
        plane = tuple(2 * value(c) * pattern(i) for i in range(128))
        for x in plane:
            assert -2184 <= x <= 1911 and tuple(digit(x, 16, j) for j in range(3)) == (
                x,
                0,
                0,
            )
        assert all(packed(plane, i) == 2 * value(c) for i in range(128))
        for i in range(16):
            b, p = divmod(48 * c + i, 1024)
            off = 128 * (1024 * b + p)
            raw[off : off + 128] = bytes([2 * value(c) % 256]) * 128
            if c:
                groups[p][b] = 2 * value(c)
    for p, A in enumerate(groups):
        c = (43 * (p // 16)) % 64
        g = 3 * c // 64
        assert A == {g + 3 * r: -8 if r < 3 else -2 for r in range(4) if c or r}
        assert 31 * sum(abs(x) for x in A.values()) <= 806
    assert len({g + 3 * r for g in range(3) for r in range(4)}) == 12
    assert max(abs(digit(z, 16, 2)) for z in range(-806, 807)) <= 3
    for i in range(-5, 6, 2):
        assert digit(8 + 2 * i, 16, 0) ** 2 == (36 if abs(i) == 1 else 4)
        assert digit(2 * i, 16, 0) ** 2 == (4 if abs(i) == 1 else 36)
    for j in range(512):
        p = 171 * (j - 1) % 512
        assert (3 * p + 1) % 512 == j and (3 * (p + 512) + 1) % 512 == j
        assert (p >= 16) == (j not in {(3 * i + 1) % 512 for i in range(16)})
    return raw


def conv(a, b):
    d = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            d[i + j] += x * y
    return d


def fourth_mask():
    assert CYL[0][:2] == (126, 31)
    assert all(comb(126, j) * 2**j < 2**129 for j in range(32))
    word = 130
    count = 0
    for final in range(-5, 6, 2):
        dp = {(0, -final): 1}
        for i in range(128):
            nxt = {}
            for (n, z), coeff in dp.items():
                for step in (0, -2, 2):
                    if step and (i >= 126 or n >= 31):
                        continue
                    j = n + int(step != 0)
                    w = z + step
                    if abs(w) > 5 or j + max(0, 125 - i) < 31:
                        continue
                    shift = word * (2 - (i % 4 == 0)) * (abs(w) == 1)
                    nxt[j, w] = nxt.get((j, w), 0) + (coeff << shift)
            dp = nxt
        poly = dp[31, final]
        count += sum((poly >> (word * s)) % (1 << word) for s in range(120, 126))
    assert count == 3826619356751085257186083177034128200
    print("Fourth-row probability lower", count, count / 2**129)
    return Fraction(count, 2**129)


def hinges(mask_probability):
    N = 93
    lam = [0] * (N + 1)
    for i in range(128):
        d = [0] * 32
        for n, k, f, _ in CYL:
            forced = sum(j <= i for j in f)
            r = min(i + 1, n)
            for u in range(k + 1):
                d[u + forced] += comb(r, u) * comb(n - r, k - u)
        assert sum(d) == MASS == 2**98
        for u, mass in enumerate(conv(d, conv(d, d))):
            lam[u] += (2 - (i % 4 == 0)) * mass
    assert sum(lam) == 224 * MASS**3
    expected = [
        min(digit(8 * i + 2 * k, 16, 1) ** 2 for k in range(-5, 6, 2))
        for i in range(32)
    ]
    v = N + 1
    mask = (1 << v) - 1
    histogram = [0] * 14337
    for end in range(1, 32, 2):
        dp = [1] + [0] * 15
        for t, mass in enumerate(lam):
            if t:
                dp = [dp[j] + dp[j - 1] for j in range(16)]
            for j in range(16):
                num = mass * expected[(2 * (2 * j - t) - end) % 32]
                dp[j] <<= v * (num // (MASS**3))
        val = dp[((end + N) // 2) % 16]
        data = val.to_bytes((val.bit_length() + 7) // 8, "little")
        for i in range((val.bit_length() + v - 1) // v):
            histogram[i] += (
                int.from_bytes(data[i * v // 8 : (i * v + v + 7) // 8], "little")
                >> (i * v % 8)
            ) & mask
    assert sum(histogram) == 2**N
    for h, bits in [(5600, 46), (7800, 74)]:
        numerator = sum(n * max(i - h, 0) for i, n in enumerate(histogram))
        lower = Fraction(numerator, (14336 - h) * 2**N)
        print(
            "Hinge", h, numerator, float(lower), float((mask_probability * lower) ** 3)
        )
        assert (mask_probability * lower) ** 3 * 2**bits > 1


def costs():
    w = 21200 - 16 * 60
    assert w == 20240
    for h in range(120, 126):
        assert 4736 <= 4 * 224 + 32 * h <= 4896
        assert 4064 <= 36 * 224 - 32 * h <= 4224
    low = Fraction(20240 * 160**2 + 960 * 832**2, 512 * UNIT)
    assert low == Fraction(230992, 10**8)
    assert 16 * 60 * 752**2 + (128 - 16) * 60 * 80**2 < 2687030695
    assert 2687030695 == min(
        [
            7432662519,
            6023979700,
            6846860027,
            7723040553,
            2687030695,
            6448873667,
            6833925009,
            7686275531,
            8410767851,
        ]
    )
    assert w * (2 * 5600 - 9632) ** 2 > 21200 * 1441**2
    charge = Fraction(w * (8800 + 2 * 7800 - 19264) ** 2, 512 * UNIT)
    assert charge > 1
    large = 9792 + 28672 + 4032 + 14336 + 224
    small = large - 14336
    rejection = Fraction(
        96 * U[(large + 49) // 50] + 416 * U[(small + 49) // 50], 512 * UNIT
    )
    assert rejection < Fraction(399, 1000)
    print(
        "Low, correction threshold, true rejection upper",
        low,
        float(charge),
        float(rejection),
    )


if __name__ == "__main__":
    l2_rows()
    hinges(fourth_mask())
    costs()
