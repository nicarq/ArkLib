from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

assert __debug__
q = 2**32 - 99
m = 65536
scale = 2**52


def atan(a, n):
    return sum(F((-1) ** j, (2 * j + 1) * a ** (2 * j + 1)) for j in range(n))


num, den = 103993, 33102
assert F(num, den) < 16 * atan(5, 10) - 4 * atan(239, 9)
assert F(99, q) < F(1, 6500) ** 2
assert 2 * 30**2 < q


def cosine(j):
    x, y = (2 * j * num) ** 2, (m * den) ** 2
    a, b = 1, 1
    for k in range(10, 0, -1):
        b *= y * (2 * k) * (2 * k - 1)
        a = b - a * x
    return 1 + a * scale // b


cos = [cosine(j) for j in range(m // 2 + 1)]
cos += cos[-2:0:-1]
values = [
    256 * scale + 2 * sum((16 - j) ** 2 * cos[i * j % m] for j in range(1, 16))
    for i in range(m)
]
curve = 2 * sum((16 - j) ** 2 * (7 * j) ** 2 for j in range(1, 16))
error = 1 + curve * scale // (8 * m * m)
r = [
    1 + isqrt((max(x, y) + error) * scale // 16**4)
    for x, y in zip(values, values[1:] + values[:1])
]
table = []
divisor = scale**4 // 2**30
for x in range(m):
    pieces = [max(r[x * b % m : x * b % m + b]) for b in (1, 16, 256, 4096)]
    table.append((prod(pieces) + divisor - 1) // divisor)
assert max(table) <= 2**21
assert q * max(table) ** 4 < 2**128
with TemporaryDirectory() as tmp:
    runner = str(Path(tmp) / "modulation")
    run(
        [
            "c++",
            "-std=c++17",
            "-O3",
            str(Path(__file__).with_name("modulation.cpp")),
            "-o",
            runner,
        ],
        check=True,
    )
    run([runner], input="\n".join(map(str, table)), text=True, check=True)

eta = F(2**32, q)
u = F(1, 6500)
price = eta**4 * F(444, 10000) + (1 + (1 + u) ** 2) * (2 + u) * u
print(float(price))
assert price**1024 * 2 ** (4096 + 460) < 1
