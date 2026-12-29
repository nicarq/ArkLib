import sys
from collections import Counter
from fractions import Fraction as F
from math import ceil, isqrt
from pathlib import Path

ARCHIVE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ARCHIVE / "l3"))
from certificate import P, cos_range, exp_up, root_up, up

M = 1024
R = F(197, 200)
alpha = F(7115, 10000)
factor = 128 * (R**2016 + R**2081) / (1024 * alpha**7)
A = [F(1234, 10**7), F(11133, 10**8)]
C = [[F(x, 10**12) for x in a] for a in ((0, 102, 600, 4500), (0, 86, 540, 3400))]
D = F(11, 10)
intervals = [1, 2, 3, 4, 6, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52]
pair = Counter((abs(i + j), abs(i - j)) for i in range(-32, 32) for j in range(-32, 32))
sing = Counter(abs(i) for i in range(-32, 32))


def data():
    mag = [ceil(P**2 * ((R**k + R**-k) / 2) ** 2) for k in range(65)]
    for j in range(257):
        g = int(j == 1)
        v = [
            root_up(x - (P - cos_range(2 * j * k, M)[1]) * P // 2)
            for k, x in enumerate(mag)
        ]
        assert all(u <= P * (1 + A[g] * k * k) for k, u in enumerate(v))
        w = 0
        for i in {j, 512 - j}:
            low = isqrt(int((1 + R * R) * P**2 - 2 * R * cos_range(i, M)[1] * P))
            assert low > 0
            w += (1 if i in (0, 512) else 2) * up(P**2, low)
        yield g, v, w


def moment(v, r, y, g):
    fine = 10**5
    eta = round(y * fine)
    assert eta > 0
    w = [exp_up(F(31 * r * (b * fine - P * eta), 128 * P * eta)) for b in v]
    x = sum(w[i] * n for i, n in sing.items())
    z = sum(w[i] * w[j] * n for (i, j), n in pair.items())
    approx = (
        (eta / fine) ** 31
        * (x / (64 * P)) ** (32 / r)
        * (z / (4096 * P**2)) ** (48 / r)
    )
    result = ceil(approx * (1 + 1e-10) * 10**12) + 1
    assert (result * fine**31) ** r * (64 * P) ** 128 >= (
        eta**31 * 10**12
    ) ** r * x**32 * z**48
    mu1 = F(sum(n * v[i] for i, n in sing.items()), 64 * P)
    mu2 = F(sum(n * (v[i] + v[j]) for (i, j), n in pair.items()), 4096 * P)
    gap = max(0, 1 + 1024 * A[g] - mu1, 2 + 4096 * A[g] - mu2)
    adj = exp_up(31 * fine * gap / (128 * eta))
    return result, adj


def norm_bounds():
    total = {(r, d): [[0] * 4 for _ in range(2)] for r in intervals for d in range(7)}
    for g, v, w in data():
        y = (
            sum(v[i] * n for i, n in sing.items()) / 64 * 32
            + sum((v[i] + v[j]) * n for (i, j), n in pair.items()) / 4096 * 48
        ) / (128 * P)
        for r in intervals:
            options = [moment(v, r, y + r * 0.001, g)]
            if r >= 12 and y < 1:
                options.append(moment(v, r, 1.1, g))
            for l in range(1, 4):
                for d in range(7):
                    total[r, d][g][l] += w * min(
                        up(b**l * adj**d, P**d) for b, adj in options
                    )
    for d in range(7):
        for g in range(2):
            for l in range(1, 4):
                h = {
                    r: ceil(total[r, d][g][l] * factor / P / 10 ** (12 * l) * 10**19)
                    for r in intervals
                }
                yield d, g, l, h
