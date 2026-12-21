from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt

from envelope import MILLION, PRICES, ROOT, K, c, grids, lower, root_upper
from examples import energies, image_prices


def spectral(path):
    digits = memoryview(path.read_bytes()).cast("b")
    assert len(digits) == 30720 * 128
    groups = [0] * 512
    energy = [0] * 512
    radix = 1 << 24
    modulus = radix**128 + 1
    for k in range(30720):
        v = digits[128 * k : 128 * (k + 1)]
        energy[k % 512] += sum(x * x for x in v)
        x = y = 0
        for z in v:
            x = x * radix + z
        for z in reversed(v):
            y = y * radix + z
        groups[k % 512] = (groups[k % 512] - radix * x * y) % modulus
    upper = []
    for r, t in enumerate(groups):
        if 2 * t > modulus:
            t -= modulus
        values = []
        for _ in range(128):
            t, b = divmod(t + radix // 2, radix)
            values.append(b - radix // 2)
        assert (
            not t
            and values[0] == energy[r]
            and all(abs(x) <= energy[r] for x in values)
        )
        assert all(values[k] == -values[128 - k] for k in range(1, 128))
        if r in (0, 140, 511):
            for lag in (1, 9, 65, 72, 127):
                expected = 0
                for offset in range(128 * r, len(digits), 512 * 128):
                    v = digits[offset : offset + 128]
                    expected += sum(
                        x * v[(i + lag) % 128] * (-1 if i + lag >= 128 else 1)
                        for i, x in enumerate(v)
                    )
                assert expected == values[lag]
        s = sum(x * x for x in values)
        assert s <= (8 * energy[r]) ** 2
        upper.append(1 + isqrt(s - 1) if s else 0)
    return [
        (energy[171 * (j - 2) % 512], upper[171 * (j - 2) % 512]) for j in range(512)
    ]


def compare(prices, fee, y, r, U, R):
    k = 14 * MILLION + 2424 * U
    d = max(0, 1286 * U - 104 * MILLION)
    b = F(480 * k, k + d)
    kactual = min(F(k, MILLION), F(189, 155) * (11 + F(1774 * 14 * R, 10**8)))
    coeff = K / b**3
    p, q = coeff.numerator, coeff.denominator * 10**6
    vmin = c.up(y, 50)
    vmax = c.up(y + 28672, 50)
    best = 0
    for v in range(vmin, vmax + 1):
        z = max(0, lower(v, y, U, r))
        best = max(best, prices[v] * q - p * z**4)
    exact = F(best, q * MILLION)
    refined = exact + coeff * kactual**4
    before = fee + K * (
        F(max(0, y - 19264) ** 4, 1100**3) + F(k + d, MILLION) ** 4 / 480**3
    )
    independent_shift = exact + coeff * F(k, MILLION) ** 4
    assert 0 <= refined <= independent_shift <= before
    return before, independent_shift, refined


def run(folder):
    table, _, rates, bands = grids()
    names = (ROOT / "pooledcost/samples.log").read_text().splitlines()
    seen = 0
    for case in (6, 17, 56):
        shape = spectral(folder / f"scatter{case}.s2")
        for draw in range(4):
            path = folder / f"scatter{case}-{draw}.bin"
            name, _, digest = names[seen].split()
            assert (
                name == f"scatter{case}"
                and digest == sha256(path.read_bytes()).hexdigest()
            )
            e = energies(path, 6144)
            weights, avg = image_prices(e, rates, bands)
            V = sum(weights)
            l, m = (
                [
                    sum(e[k] for k in range(j, 3072, 512) if k % 3 == d)
                    for j in range(512)
                ]
                for d in range(2)
            )
            totals = [0] * 3
            for j, (U, R) in enumerate(shape):
                block = range((j // 8) * 8, (j // 8 + 1) * 8)
                k = (
                    sum(weights[n] for n in block) // max(weights[n] for n in block)
                    if j < 240
                    else 1
                )
                cap = (
                    next(
                        c0
                        for c0 in (5500, 6000, 14336)
                        if max(avg[n] for n in block) <= c0
                    )
                    if j < 240
                    else 14336
                )
                prices, fee = table[bands[j], cap, k]
                y = l[j] + m[j]
                rad = root_upper(l[j - 2]) + 16 * root_upper(m[j - 1])
                col = compare(prices, fee, y, rad, U, R)
                for t, x in enumerate(col):
                    totals[t] += weights[j] * F(ceil(MILLION * x), MILLION)
            owed = [ceil(x / V) for x in totals]
            old = (
                (ROOT / "fourword/residual/examples.log").read_text().splitlines()[seen]
            )
            assert owed[0] == int(old.split()[-1])
            print(case, draw, "original, inverse, spectral ppm ceilings", *owed)
            seen += 1
    assert seen == len(names) == 12


if __name__ == "__main__":
    run(PRICES.parent)
