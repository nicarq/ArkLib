from fractions import Fraction as F
from math import ceil, comb, factorial
from collections import Counter
from pathlib import Path
import sys
from itertools import product
from curves import S
from sparse_profile import summary, overflow

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "lowcost"))
from tailsingle import absolute, reference, radical, bias, loss, Q

SELECT = F(1000421, 10**6)
SLOPE = 8
GAP = S - F(3, 5) * 509958579976
DEBIT = F(15037, 25000)
ALPHA = F(3, 5)


def low_error(n, h):
    eps = radical(bias(h)) if h >= 0 else 0
    rho = radical(F(2**32, Q) ** 1024) if h < 0 else 1
    return rho * sum(
        x * (loss(v, k) + eps)
        for v, row in enumerate(absolute(n))
        for k, x in enumerate(row)
        if k and x
    )


def t1_densities():
    RAW_DENSITY = F(201, 200)
    MASS_SCALE = 10**18
    assert F(251, 250) * F(2**32, Q) ** 1024 <= RAW_DENSITY
    counts = [1]
    for j in range(128):
        w = 2 - (j % 4 == 0)
        fresh = [0] * (len(counts) + 64 * w)
        for r, m in Counter(w * d * d for d in range(-8, 8)).items():
            for i, t in enumerate(counts):
                fresh[i + r] += m * t
        counts = fresh
    assert sum(counts) == 16**128
    energy = RAW_DENSITY * F(sum(counts[8201:]), 16**128)
    mu = F(352, 7)

    def law(l):
        return [
            sum(
                F(factorial(2 * k) * comb(2 * k, j), factorial(k) * factorial(j)) * l**j
                for j in range(2 * k + 1)
            )
            for k in range(23)
        ]

    moments = law(28 / mu)
    z = law(0)
    for _ in range(63):
        moments = [sum(moments[j] * z[k - j] for j in range(k + 1)) for k in range(23)]
    spectral = RAW_DENSITY * (16 * mu / 38000) ** 44 * factorial(22) * moments[-1]
    assert energy * MASS_SCALE <= 343 and spectral * MASS_SCALE <= 451
    print(
        "T1 per-cell exceptions scaled by 10^18",
        ceil(energy * MASS_SCALE),
        ceil(spectral * MASS_SCALE),
    )
    return 13888 * F(343 + 451, MASS_SCALE)


def exceptions():
    assert tuple(reference()[1:3]) == (0, 157352)
    assert 425**2 > 157352
    low = F(0)
    for marked, src in [(176, 4), (512, -1)]:
        b1 = ceil(10**9 * low_error(1, src))
        b2 = ceil(10**6 * low_error(2, src))
        loss = marked * (F(b1, 4 * 10**9) ** 2 + F(b2, (425**2 - 157352) * 10**6) ** 2)
        low += loss
        print(
            "marks, reference, mean error in 10^-9, second error in 10^-6, raw mass in 10^-12",
            marked,
            src,
            b1,
            b2,
            ceil(10**12 * loss),
        )

    for i, j, k in product(range(-8, 8), repeat=3):
        z = i + 16 * j + 256 * k
        assert 126976 * k * k <= 3 * z * z + 83776
        for cap in (4, 6, 7, 8):
            assert abs(k) <= cap or abs(z) >= 256 * cap + 120
    assert F(448 * 83776, 126976) < 296
    assert F(3 * 54408, 1000 * 126976) < F(1286, 10**6)
    u = 0
    for d, w, a, r, k, s in summary():
        u = max(u, a)
        print(
            "residues, active window, U, R, h, s, k",
            d,
            w,
            a,
            r,
            296 + ceil(F(1286 * a, 10**6)),
            s,
            k,
        )
    assert u <= 694488
    high = max(overflow(d) for d in range(1, 5))
    assert high <= F(55, 10**15)
    raw = low + F(1, 2**128) + F(218, 2**289) + high
    selected = F(204, 10**12) + t1_densities()
    eta = ceil((SELECT * raw + selected) * 10**12)
    print("selected exceptional mass in 10^-12", eta)
    return F(eta, 10**12)


def transfer(total, minimum):
    eta = exceptions()
    k = F(S - minimum, SLOPE)
    b = ceil((SELECT * (total - minimum) + (S - minimum) * eta) / SLOPE)
    assert minimum <= 0 and total >= minimum
    assert 2 * ALPHA * k <= S and DEBIT * k <= S and 2 * DEBIT <= SLOPE
    charge = F(1000, 199) / GAP * (S - DEBIT * (k - b))
    print("k, b, ceiling in billionths", k, b, ceil(charge * 10**9))
    return charge
