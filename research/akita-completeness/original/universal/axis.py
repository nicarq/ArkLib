from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

assert __debug__
q = 2**32 - 99
n = 1024
assert q**2048 > 2**65535
assert pow(q, n, 4096) == 1 and pow(q, n // 2, 4096) != 1


def sine(z):
    return z * (1 - z**2 / 6 + z**4 / 120)


def autocorrelation():
    m = 65536
    scale = 10**8
    height = []
    for j in range(m // 2):
        x = F(2 * j + 1, 2 * m)
        z = F(333, 106) * x
        w = F(355, 113) * min(16 * x % 1, 1 - 16 * x % 1)
        h = sine(w) / (16 * (sine(z) - z**7 / 5040)) + F(24, m)
        height.append(1 + isqrt(int((h**2 + F(1, 3000)) * scale**2)))
    height += height[::-1]
    peak = [max(height[i], height[(i + 1) % m]) for i in range(m)]
    assert m * max(peak) ** 2 < 2**80

    def encode(v):
        return int.from_bytes(b"".join(x.to_bytes(10, "little") for x in v), "little")

    conv = (encode(height[::-1]) * encode(peak * 2)).to_bytes(30 * m, "little")
    r = [
        int.from_bytes(conv[10 * i : 10 * (i + 1)], "little")
        for i in range(m - 1, 2 * m - 1)
    ]
    for j in (0, 1, 17, m // 2, m - 1):
        assert r[j] == sum(a * peak[(i + j) % m] for i, a in enumerate(height))

    w = q * scale**2
    bounds = [(x * (q // m + 1) * 2**30 + w - 1) // w for x in r]
    values = []
    for x in range(m):
        pieces = [max(bounds[x * b % m : x * b % m + b]) for b in (1, 16, 256, 4096)]
        values.append((prod(pieces) + 2**82 - 1) // 2**82)
    return values, F(sum(height) * (q // m + 1), q * scale)


table, a1 = autocorrelation()
with TemporaryDirectory() as tmp:
    runner = str(Path(tmp) / "trace")
    run(
        [
            "c++",
            "-std=c++17",
            "-O3",
            str(Path(__file__).with_name("trace.cpp")),
            "-o",
            runner,
        ],
        check=True,
    )
    run([runner], input="\n".join(map(str, table)), text=True, check=True)
eta = F(2**32, q)
delta = F(99, q)
assert 88 + 4 + 32 < 128
assert 30 * 4 - 22 - 16 == 82
assert (
    eta**4 * 64
    + q**3 * (2 * eta * delta * a1**8 + delta**2) ** 2
    + 2 * eta**2 * 2**20 * q * (2 * eta * delta * a1**8 + delta**2)
    < 128
)
assert q**1024 > 2**32767
assert 32767 - 7 * 1024 - 4096 * 6 > 1000
print("single middle sign, joint images on six fixed bands")
