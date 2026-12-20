from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, gcd
from os import environ
from pathlib import Path
from sys import path

from spectrum_one import CAPS, Q, sqrt_up

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
FEW = Path(environ.get("FEW", SRC / "fewlanes")).resolve()
path.insert(0, str(FEW))

from incidence import distinct, maps, partitions, rank
from mask_law import SHELL, binomial_tail, twos

ATOMS = {2: F(1, CAPS[0]), 4: F(1, CAPS[1]), 6: F(1, 27000000000)}
CENTER = F(256, 10000)


def atoms():
    complete = SHELL // comb(64, 31)
    assert F(complete * comb(63, 30), SHELL) > F(484, 1000)
    assert min(twos(j) for j in range(64)) > F(133, 1000)
    assert comb(31, 10) <= complete
    assert F(2 * comb(62, 30) * comb(30, 10), SHELL) > F(175, 1000)
    previous = F(8**6)
    total = F()
    for a in range(300, 496, 5):
        b = max(0, 133 - (495 - a) * 4 // 5)
        x = F(8, Q) + sqrt_up(F(2000, 3141 * (a + 4 * b))) + F(8, 2**150)
        value = x**6
        fail = min(1, binomial_tail(484, a + 1) + binomial_tail(133, b))
        assert value <= previous
        total += (previous - value) * fail
        previous = value
    assert total + previous < CENTER**6
    print("sixth moment times 10^18", ceil(10**18 * (total + previous)))
    for t, limit in ATOMS.items():
        zero = (CENTER / 2) ** t + binomial_tail(175, t)
        dense = sqrt_up(CENTER ** (2 * t) * 10**20 / (65 - t)) / 10**10
        assert max(zero, dense) < limit
        print(
            "rank",
            t,
            "atom denominators",
            int(1 / zero),
            int(1 / dense),
            "use",
            limit.denominator,
        )


def early():
    periods = []
    for p in range(1, 41):
        u = p // (p & -p)
        if u > 9:
            continue
        periods.append(p)
        g = gcd(256, 6 * p)
        shift = next(d for d in range(p) if (6 * d - 2) % g == 0)
        assert all((6 * ((j + shift) % p) - 6 * j - 2) % g == 0 for j in range(p))
        assert all(
            {(b * 256 + c) % (6 * p) for c in range(256)} == set(range(6 * p))
            for b in (0, 32)
        )
    assert len(periods) == 20
    assert 60 * 512**2 < 4031**2
    miss = F(61, 2**60) + binomial_tail(175, 60)
    assert miss < F(1, 2**53)
    loss = miss + F(1, 2**50) + F(1, 2**84) + F(1, 2**504) + F(12 * 33 * 256, Q**4)
    assert F(251, 250) * loss < F(1, 2**39)
    print("periods", *periods)
    print("noninvariance exception times 10^18", ceil(10**18 * miss))


def geometry():
    assert 64**2 * 2 < Q
    assert pow(2, (Q - 1) // 2, Q) == Q - 1
    assert all(sum(map(abs, row)) <= 4 for m in maps("both") for row in m)
    for source in (0, 1):
        matrices = maps(("even", "odd")[source])
        for j, mat in enumerate(matrices):
            assert all(not any(mat[i]) for i in range(4) if (i + j + source) % 2)
        for i, j in combinations(range(8), 2):
            assert rank(matrices[i] + matrices[j], Q) == 4
        for parity in (0, 1):
            start = (parity + source) % 2
            fixed = [matrices[j][start] for j in range(parity, 8, 2)]
            assert rank(fixed, Q) == 4
            for j in range(parity, 8, 2):
                a, b, c, d = matrices[j][start]
                second = (
                    matrices[j][2]
                    if start == 0
                    else tuple(
                        x + y
                        for x, y in zip(matrices[j][1], matrices[j][3], strict=True)
                    )
                )
                assert second == (
                    (a + b, a - b, c + d, c - d) if source else (b, 2 * a, d, 2 * c)
                )
    print("two source parities, four bases and 56 pairs")


def proportional(sites):
    by_group = Counter(g for g, j in sites)
    n = sum(min(2, t) for t in by_group.values())
    parities = {j % 2 for g, j in sites}
    assert 2 <= n <= 4
    if len(parities) == 2:
        return ATOMS[min(2 * n, 6)]
    maximum = 16
    return (2 * maximum) ** n // 2 * ATOMS[2 * (n - 1)]


def test_size(sites):
    singles = [(g, j) for (g, j), m in sites.items() if m == 1]
    if len({j % 2 for g, j in singles}) == 2 and len({g for g, j in singles}) > 1:
        return 4
    if len(sites) == 2 and len(singles) == 2:
        return 4 if len({j % 2 for g, j in singles}) == 2 else 2
    return 2


def incidences(r):
    counts = Counter()
    extra = F()
    for groups in partitions(r):
        w = distinct(tuple(sorted(Counter(groups).values())))
        for js in product(range(8), repeat=r):
            sites = Counter(zip(groups, js, strict=True))
            t = test_size(sites) if len(sites) > 1 else 0
            counts[t] += w
            if r >= 3 and t:
                extra += w * proportional(sites)
    assert sum(counts.values()) == 224**r
    return F(counts[2], 224**r), F(counts[4], 224**r), extra / 224**r


def read_spectrum():
    table = {}
    for row in (HERE / "spectrum_one.log").read_text().splitlines():
        d, cap, n, b, c, e = map(int, row.split())
        table[d, cap] = (0, 0, F(b, 1000), F(c, 1000), F(e, 1000))
        assert n > 0
    assert set(table) == set(product(range(8), CAPS))
    return table


def errors():
    rows = read_spectrum()
    result = [[F()] * 5 for _ in range(8)]
    single = (0, 0, F(1, 1000), F(3, 100), 2)
    for r in range(2, 5):
        first, second, extra = incidences(r)
        print(
            "power",
            r,
            "weak, strong and proportional times 10^12",
            *(ceil(10**12 * x) for x in (first, second, extra)),
        )
        assert F(1, 500000) * 2 * r * 43 ** (r - 1) < single[r]
        for d in range(8):
            cost = first * rows[d, CAPS[0]][r] + second * rows[d, CAPS[1]][r]
            result[d][r] = cost + single[r] + (0, 0, 0, 14000, 331500)[r] * extra
    for d, line in enumerate(result):
        print("digit", d, "errors times 10^6", *(ceil(10**6 * v) for v in line[2:]))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    atoms()
    early()
    geometry()
    errors()
