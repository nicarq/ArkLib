from array import array
from bisect import bisect_right
from fractions import Fraction as F
from math import factorial, isqrt
from subprocess import run

Q = 1 << 32
q = Q - 99
M = 1 << 18
B = 1 << 84
D = 1 << 14


def cosine_bound(k):
    t = 2 * k + 1
    z = F(314159 * t, 100000 * M)
    if 2 * t <= M:
        y = sum((-1) ** i * z ** (2 * i) / factorial(2 * i) for i in range(5))
    else:
        z = F(314160 * (M - t), 100000 * M)
        y = -sum((-1) ** i * z ** (2 * i) / factorial(2 * i) for i in range(6))
    return -((-B * y.numerator) // y.denominator)


def digit_cells():
    cosine = [cosine_bound(k) for k in range(M // 2)]

    def cosodd(t):
        k = t % (2 * M)
        if k > M:
            k = 2 * M - k
        if k % 2:
            return cosine[k // 2]
        return B if k == 0 else cosine[k // 2 - 1]

    lowers = [B]
    for _ in range(65535):
        lowers.append(lowers[-1] * (D - 1) // D)
    reverse = lowers[::-1]
    half = []
    for i in range(M // 2):
        t = 2 * i + 1
        cs = [cosodd(d * t) for d in range(1, 16)]
        v = [0, B]
        s = B
        for c in cs:
            s += 2 * c
            v.append(v[-1] + s)
        numerator = max(v[j] + v[16 - j] for j in range(9))
        upper = min(B, isqrt(numerator * B) // 16 + 1 + (13 * B + M - 1) // M)
        j = len(lowers) - bisect_right(reverse, upper)
        if lowers[j] < upper:
            j -= 1
        assert 0 <= j < 65536 and lowers[j] >= upper
        half.append(j)
    return array("H", half + half[::-1])


def main():
    cells = digit_cells()
    raw = run(["./aliases"], input=cells.tobytes(), capture_output=True, check=True)
    counts = array("I")
    counts.frombytes(raw.stdout)
    assert len(counts) == 1 << 20 and 4 * sum(counts) == q - 1
    p = B
    total = 0
    for c in counts:
        total += 4 * c * p
        p = (p * (D - 1) + D - 1) // D
    print("off-diagonal table", total, B, float(F(total, B)))
    assert total * 1000 < 94 * B
    run(["./cutoff"], check=True)
    root_error = F(1, 3000)
    assert root_error**2 > F(396, q)
    A = F(1, 16) + F(15, 16) * (
        (F(19, 100) + 2 * F(94, 1000)) * F(Q, q) ** 2 + root_error * (2 + root_error)
    )
    u = F(15, 16)
    V = 1 - 2 * (u * F(Q, q) - F(198, q)) + F(Q, q) * (u + 7 * u * u) / 8
    print("A and V", float(A), float(V))
    assert A < F(647, 1000) ** 2 and V < F(107, 1000) ** 2
    assert F(754, 1000) ** 2 < F(57, 100)
    assert 28 * 1024 * q * F(57, 100) ** 512 * 2**368 < 1
    print("expected squared maximum below 0.57, assignment cost below 2^(-368)")


if __name__ == "__main__":
    main()
