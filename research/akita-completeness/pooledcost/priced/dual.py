from fractions import Fraction as F
from functools import cache
from json import loads
from math import ceil
from pathlib import Path

from event_lists import quote, t, CAPS
from price_tables import ROOT, IMAGE, UNIT, weight

ALPHA = F(3, 5)
D = ALPHA + t.BETA
EXP = (0, 1, 2, 4)
RATE = 10**12


def classes(joint):
    return (
        ((0, 80), (1, 144), (2, 32), (3, 240), (5, 16))
        if joint
        else ((4, 80), (5, 160), (2, 32), (3, 240))
    )


@cache
def moments():
    out = {}
    profiles = loads((ROOT / "priced.json").read_text())
    profiles.extend(loads((ROOT / "active.json").read_text()))
    for l, joint, opening, values in profiles:
        assert (l, joint, opening) not in out
        groups = [
            t.tops([F(x, t.SCALE) for x in col], cap)
            for col, cap in zip(zip(*values, strict=True), CAPS, strict=True)
        ]
        out[l, joint, opening] = list(quote.join(*groups))
    return out


@cache
def rows(l, joint, opening, h0):
    out = []
    for mass, mu, v, w, h in moments()[l, joint, opening]:
        mu, v, w, h = map(F, (mu, v, w, h))
        a = max(F(), h - h0)
        second = v**2 + 2 * mu * a + a**2
        fourth = w**4 + 4 * a * v * w**2 + 6 * a**2 * v**2 + 4 * a**3 * mu + a**4
        out.append((mass, (1, (mu + a) / 1000, second / 10**6, fourth / 10**12)))
    assert sum(m for m, _ in out) == 1
    return out


def polynomial(coefs, offset):
    return sum(c * offset**k * 1000 ** (4 - k) for c, k in zip(coefs, EXP, strict=True))


def derivative(coefs, offset):
    _, b, c, d = coefs
    return 10**9 * b + 2 * 10**6 * c * offset + 4 * d * offset**3


def needed(table, h, coefs):
    assert min(coefs) >= 0 and coefs[-1] > 0 and RATE == UNIT
    k = 0
    while derivative(coefs, k - 1) >= 0:
        k -= 1
    assert derivative(coefs, k - 1) < 0 <= derivative(coefs, k)
    floor = polynomial(coefs, k) - derivative(coefs, k)
    assert floor <= polynomial(coefs, k - 1)
    gap = -floor
    for x, y in table:
        a = x - h
        lower = polynomial(coefs, a) if a >= k else floor
        gap = max(gap, y * 10**12 - lower)
    return -(-gap // 10**12)


def quotes(l, joint, z, values, tables):
    bill = F()
    for i, n in classes(joint):
        h, *c = values[str(i)]
        assert needed(tables[i], h, c) <= 0
        total = F()
        for mass, terms in rows(l, joint, i < 2, h):
            price = sum(k * v for k, v in zip(c, terms, strict=True)) / RATE
            total += mass * max(F(), price - t.BETA - z)
        assert isinstance(total, F)
        bill += weight(i % 4) * n * total
    return (z * t.S + D * bill) / (D + z)


def loss(dense):
    assert quote.DENS == F(201, 200) and t.S == 512 * 10**9
    assert D == F(15037, 25000) and quote.TRANS == F(200, 199)
    assert quote.G == t.S - ALPHA * 509958579976
    p = 512 * quote.DENS * (1 - F(quote.CDF[IMAGE], quote.MASS))
    assert p < F(6, 10**7)
    return p + F(204 + 427 * dense, 10**12) + F(1, 2**32)


def main():
    assert __debug__
    tables = loads((ROOT / "tables.json").read_text())
    data = loads(Path(__file__).with_name("prices.json").read_text())
    assert [(l, joint) for l, joint, z, values in data] == [
        (l, joint) for joint in (True, False) for l in (5, 4)
    ]
    from activity import PLAN

    active = loads(Path(__file__).with_name("active_prices.json").read_text())
    assert [(l, joint) for l, joint, _, _ in active] == [(l, False) for l in PLAN]
    for l, joint, z, values in data + active:
        assert z >= 0
        value = quotes(l, joint, F(z, RATE), values, tables)
        factor = 10**9 * 5 * quote.TRANS / quote.G
        extra = t.S * loss(joint)
        print(
            "case, joint, dual, retained ppb, loss ppb, total ppb",
            l,
            int(joint),
            z,
            ceil(value * factor),
            ceil(extra * factor),
            ceil((value + extra) * factor),
        )


if __name__ == "__main__":
    main()
