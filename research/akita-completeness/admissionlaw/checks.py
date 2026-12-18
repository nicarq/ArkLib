"""Independent integer checks of shell counts, orbit actions and paired moments."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
from encoding import SHELL, hinge, vertex_counts, seven
from prices import LIMIT, S, price
from prefix import column_law


def frequencies():
    reps = range(1, 128, 2)
    for k in range(1, 256, 2):
        assert sorted(min((u*k) % 256, (-u*k) % 256) for u in reps) == list(reps)
    for k in range(1, 128):
        auto = [0]*128
        for u in reps:
            for exp in [u*k, -u*k]:
                auto[exp % 128] += 1 if exp % 256 < 128 else -1
        assert not any(auto)
    signs = [[(-1)**((i&t).bit_count()) for i in range(8)] for t in range(8)]
    for i in range(8):
        for j in range(8):
            assert sum(v[i]*v[j] for v in signs) == 8*(i == j)
    print("128 odd frequencies, 127 integer differences, 64 Walsh products")
    return signs


def independent_counts():
    table = [Counter() for _ in range(32)]
    table[0][0] = 1
    for c in ([0]*48+[1]*32+[2]*48):
        for j in range(31, 0, -1):
            for z, weight in table[j-1].items():
                table[j][z-c] += weight
                table[j][z+c] += weight
    assert table[31] == vertex_counts()
    counts = seven()
    assert sum(counts.values()) == SHELL**7
    assert all(counts[-k] == n for k, n in counts.items())
    for base in [2, 3, 7]:
        assert sum(n * base**(k+434) for k, n in counts.items()) == (
            sum(n*base**(k+62) for k, n in table[31].items()))**7
    bits = 7*SHELL.bit_length()+1
    assert sum(n << ((k+434)*bits) for k, n in counts.items()) == (
        sum(n << ((k+62)*bits) for k, n in table[31].items()))**7
    for d in range(-80, 81, 16):
        for x in range(63):
            assert max(d+x, 0)+max(d-x, 0) == 2*max(d, 0)+max(x-abs(d), 0)
            assert 4*abs(d)*max(x-abs(d), 0) <= x**2
    assert hinge(0) == 4 and hinge(64) == 64 and hinge(-64) == 0
    print("DP shell, carry-free seventh power, hinge and all binary offsets")


def colex_check():
    limit = 1 << 98
    residual = limit
    sites = []
    index = 127
    for remaining in range(31, 0, -1):
        while comb(index, remaining) > residual:
            index -= 1
        sites.append(index)
        residual -= comb(index, remaining)
        index -= 1
    assert residual == 0
    assert sum(comb(x, i+1) for i, x in enumerate(reversed(sites))) == limit
    lower = [0]*32
    equal = 1
    chosen = 0
    base = 1 << 130
    for i in range(127, -1, -1):
        magnitude = int(i < 48)+int(i < 80)
        signed = base**(2+magnitude) + base**(2-magnitude)
        for k in range(31, 0, -1):
            lower[k] += lower[k-1]*signed
        if i in sites:
            lower[chosen] += equal
            equal *= signed
            chosen += 1
    assert chosen == 31 and (limit << 31) < base
    assert lower[31] == sum(n*base**(62+v) for v, n in column_law(1).items())
    print("Full 98-bit colex prefix matched signed bit-order counting.")


def transformed_product(mask, row, u):
    out = [0]*128
    for k, value in mask:
        for j, x in enumerate(row):
            wrap, pos = divmod(k*u+j, 128)
            out[pos] += (-1 if wrap % 2 else 1) * x * value
    return out


def direct(signs):
    rng = Random(1019)
    masks = [[(k, rng.choice([-1, 1])) for k in rng.sample(range(128), 31)] for _ in range(8)]
    rows = [[rng.randint(-16, 15) for _ in range(128)] for _ in range(8)]
    for coherent in [False, True]:
        if coherent:
            rows, masks = [rows[0]]*8, [masks[0]]*8
        costs = []
        for u in range(1, 128, 2):
            transformed = [transformed_product(c, x, u) for c, x in zip(masks, rows)]
            cols = list(zip(*transformed))
            for pat in signs:
                costs.append(sum(sum(a*b for a, b in zip(pat, y))**2 for y in cols))
        target = 31*sum(t*t for row in rows for t in row)
        assert len(costs) == 512 and sum(costs) == 512*target and min(costs) <= target
        assert sum(costs[::8]) != 64*target and sum(costs[:8]) != 8*target
        if coherent:
            assert costs.count(0) == 448
        print("orbit with identical rows and masks" if coherent else "mixed orbit",
              min(costs), target, max(costs))


def moment_checks():
    patterns = list(product((-1, 1), repeat=8))
    for diag, noise in [(0, 0), (3, 5), (3, -800)]:
        def terms(x):
            a = sum((i+j+1)*x[i]*x[j] for i in range(4) for j in range(4, 8))
            b = diag*(x[0]*x[1]+x[5]*x[6])
            return a+b+noise, a
        y, z = zip(*(terms(x) for x in patterns))
        assert sum(z) == 0 and sum(y) == len(y)*noise
        assert Counter(y) == Counter(v-2*u for v, u in zip(y, z))
        assert sum(map(abs, y)) >= sum(map(abs, z))
        assert sum(max(-a, 0) for a in y)*2 == sum(map(abs, y))-len(y)*noise
        assert sum(max(-a, 0) for a in y)**2 <= sum(a <= 0 for a in y)*sum(a*a for a in y)
        assert sum(a*a for a in z)**3 <= (sum(map(abs, z))**2 * sum(a**4 for a in z))
    print("three exact 256-sign cut checks, including zero lower-tail probability")


def boundaries():
    assert LIMIT*31 + 4 == S
    assert 8*31*32 < (2**32-99)//2
    assert (31*2)**2 > 224*F(31, 128)
    assert SHELL == comb(128, 31) << 31
    for e in [24_314_375, 24_314_376]:
        p = price(e)['pass_lower_1e12']
        fits = ((10**12-p)**4096 << 170) < (10**12)**4096
        assert fits == (e == 24_314_375)
    q = 10**9-1791598
    for _ in range(12):
        q = (q*q + 10**9 - 1)//10**9
    assert q == 645836
    print("2^-170 threshold for the mean calculation 24314375, Lean ceiling in ppb", q)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    independent_counts()
    colex_check()
    direct(frequencies())
    moment_checks()
    boundaries()
