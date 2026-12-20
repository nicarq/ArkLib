from fractions import Fraction as F
from itertools import product
from math import ceil, floor

from atoms_mean import CAPS, EXCEPTION, HERE, SMALL

NAMES = ("direct", "response")
CENTER = (0, 0, F(1, 1000), F(3, 100), 2)
FLAT = (0, 0, 0, 14000, 331500)
ALT = F(15, 1000)


def read_spectra():
    values = {}
    for row in (HERE / "atoms_mean.log").read_text().splitlines():
        if row.startswith("spectrum "):
            d, k, _, a, b, c = map(int, row.split()[1:])
            values[d, k] = (0, 0, F(a, 1000), F(b, 1000), F(c, 1000))
    assert set(values) == set(product(range(8), CAPS))
    return values


def read_prices():
    rates = {}
    bases = {}
    for row in (HERE / "prices_mean.log").read_text().splitlines():
        name, label, *data = row.split()
        if label == "digit":
            rates[name, int(data[0])] = (0, *(F(int(x), 10**6) for x in data[1:]))
        if label == "baseline":
            bases[name] = int(data[0])
        if label == "fee":
            points = F(int(data[-1]), 10**12)
    assert set(rates) == set(product(NAMES, range(8)))
    assert set(bases) == set(NAMES) and 0 < points < 1
    return rates, bases, points


def report():
    rates, bases, points = read_prices()
    spectra = read_spectra()
    assert F(87, 6100) + F(3, 112) * (SMALL - F(87, 6100)) < ALT
    marked = F(6, 112) + F(4, 14**2)
    few = F(7, 112**2)
    triple = F(16**3, 2 * 18000000) + F(1, 469000)
    pairs = F(86**2, 18000000) + F(2, 6100)
    sharpened = EXCEPTION + ALT * marked + (SMALL - ALT) * few + max(triple, pairs)
    assert sharpened < F(4, 1000)
    broad = F(318, 6100)
    small = F(86, 6100)
    assert broad < F(53, 1000)
    three = F(32**3, 2 * 18000000)
    two = F(86 * 318, 18000000)
    cubic = broad * (F(3, 112) + F(1, 14**2)) + three / 4 + 3 * (broad + small) / 8
    quartic = EXCEPTION + broad * marked + max(three, two)
    assert cubic < F(27, 1000) and quartic < F(8, 1000)
    print("paired quartic in ppb", ceil(10**9 * sharpened))
    print(
        "general cubic and quartic in ppb", *(ceil(10**9 * x) for x in (cubic, quartic))
    )
    assert 331500**3 < 14000**4
    for name in NAMES:
        ranks = {}
        for k in CAPS:
            terms = [
                sum(rates[name, d][r] * spectra[d, k][r] for d in range(8))
                for r in range(2, 5)
            ]
            print(
                name,
                "k",
                k,
                "terms",
                *(ceil(x) for x in terms),
                "sum",
                ceil(sum(terms)),
            )
            ranks[k] = sum(terms)
        assert ranks[CAPS[0]] > ranks[CAPS[1]]
        flat = [sum(rates[name, d][r] for d in range(8)) * FLAT[r] for r in (3, 4)]
        center = sum(
            rates[name, d][r] * CENTER[r] for d in range(8) for r in range(2, 5)
        )
        print(
            name,
            "center and point",
            ceil(center + points),
            "parallel",
            *(ceil(x) for x in flat),
        )
        fixed = bases[name] + center + points + ranks[CAPS[0]]
        for label, cube, fourth in (
            ("paired", 15, 4),
            ("general", 27, 8),
            ("fallback", 53, 55),
        ):
            price = fixed + (cube * flat[0] + fourth * flat[1]) / 1000
            print(name, label, "per mille", cube, fourth, "ppb", ceil(price))
            if name == "direct":
                assert ceil(price) < 4000000
        if name == "direct":
            room = 3999999 - fixed - EXCEPTION * flat[1]
            cutoff = floor(10**6 * room / sum(flat))
            assert cutoff >= 72000
            print("common parallel ppm with extra .002 quartic", cutoff)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    report()
