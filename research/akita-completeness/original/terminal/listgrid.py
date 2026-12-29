import json
from math import factorial
from pathlib import Path

from law import F, exp, p

assert __debug__
G = 2**20
M = 2048
L = 64 * M
S = 2**60
BASE = F(6699, 16)
B = [F(9, 20)] + [
    F(99, 2 * 64**j) + F(32 * (64**j - 1), 63 * 64**j) for j in range(2, 5)
]
WAVE = json.loads(Path(__file__).with_name("wave.json").read_text())


def circle():
    def tan_inv(n, k):
        return sum(F((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(k))

    pi = F("3.141592653589793238462643")
    assert pi < 16 * tan_inv(5, 20) - 4 * tan_inv(239, 5)
    assert 16 * tan_inv(5, 21) - 4 * tan_inv(239, 6) < pi + F(1, 10**24)
    x = 2 * pi / L
    assert 2 * F(1, 10**24) / L + x**5 / factorial(5) < F(1, S)
    a = round(S * (1 - x**2 / 2 + x**4 / 24))
    b = round(S * (x - x**3 / 6))
    u, v = S, 0
    out = []
    for _ in range(L):
        out.append(u)
        u, v = (u * a - v * b) // S, (u * b + v * a) // S
    assert 8 * L < S
    assert F(8 * L * 1500, S) < F(1, G)
    return out


def lower():
    pi = F(314, 100)
    assert exp(F(694, 1000), False) > 2 and exp(F(51, 10), False) > 156
    assert (
        2 * sum(F(1, j) for j in range(1, 11)) + 1 + F(64, 1) / (pi * F(19, 2))
    ) < 3 * pi
    assert F(22, 7) / (6 * (1 - F(22, 7) ** 2 / 24)) < 1
    assert 1024 + 63 * 5 < 1340
    total = F(0)
    for k in range(5):
        n = 64**k
        for r in range(1, 64):
            x = pi * F(min(r, 64 - r), 64)
            s = x - x**3 / 6 + x**5 / 120 - x**7 / 5040
            assert s > 0
            if not k:
                u = F(99 * r, 64)
                total += (1 + 3 * min(1, F(22, 7) * abs(u - round(u)))) / (2 * s * s)
                continue
            h = 1 + (n.bit_length() - 2) * F(694, 1000)
            first = (1 + 3 * min(1, F(312 * r, n * 64))) * 64 / (s * pi * r)
            tail = ((h + 3 * min(h, F(61, 10))) / pi + F(1, 2) + F(2, n)) / s
            total += first + tail
    assert total + 670 + F(1, 5) < 13000


def modes():
    assert p % 64 == 29
    assert sum(abs(z) for a, b, z in WAVE) < 1500 * G
    assert max(B) < 1
    v = sum(F(abs(z), G) for a, b, z in WAVE)
    assert v + sum(F(2048, 3) + 32 * b for b in B) + F(1, 5) < 4090
    seen = {}
    for a, b, z in WAVE:
        for h in (-1, 1):
            t = h * (a * (p // 64) + b) % p
            assert t and t not in seen
            seen[t] = F(abs(z), 2 * G)
    assert max(seen.values()) < 200
    high = set()
    for k, b in zip([1048576, 16384, 256, 4], B, strict=True):
        assert (2048 + 128 * b) / F("3.14") ** 2 < 225
        for n in range(-31, 32):
            if n:
                t = n * k % p
                assert t and t not in high
                high.add(t)
                assert seen.get(t, 0) + F(225, n**2) < 234
    assert 4 * (F(225, 32**2) + F(4 * 225, p - 1)) < 1
    curve = sum(F(abs(z), G) * (F(b) - F(29 * a, 64)) ** 2 for a, b, z in WAVE)
    assert F(22, 7) ** 2 * curve / (2 * M * M) < F(1, 200)


def table():
    c = circle()
    assert BASE * G == int(BASE * G)
    for j in range(1 + M // 2):
        vals = []
        for h in range(-32, 32):
            u = (
                int(BASE * G)
                + sum(
                    z * c[(a * h * M + (64 * b - 29 * a) * j) % L] for a, b, z in WAVE
                )
                // S
            )
            t = F(99 * j, M)
            w = (32 + t if h == -32 else abs(h + t)) / 64
            bound = h * h + max(0, w - B[0]) * (64 + w + B[0])
            assert F(u - 1, G) - F(1, 200) >= bound
            assert 0 <= u < 1600 * G
            vals.append(u)
        yield vals[32:] + vals[:32]


if __name__ == "__main__":
    lower()
    modes()
    assert F(64 * L, S) < F(1, 10000)
    assert F(1, 16) + F(1, 200) + F(4 + 4 * 68 * 2, G) < F(7, 100)
    assert 1600 * G * p < 2**64 and 6000 * G**2 < 2**64
    print(*(int(x * G) for x in B))
    for row in table():
        print(*row)
