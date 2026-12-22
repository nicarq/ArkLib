import json
from math import prod
from pathlib import Path
from random import Random

from anglescan import CHANNELS
from certify import K, Q, check, eq, fourier, groups, labels, op, wave
from guide import quotes
from verify_prices import D, check_chord


def audit_angular():
    table = check()
    db = {
        tuple(row[:5]): row[5]
        for row in (
            list(map(int, x.split())) for x in Path("hist.out").read_text().splitlines()
        )
    }
    rng = Random(0)
    total = 0
    highest = 0
    for n in range(24, 105, 4):
        for d in range(8, 129 - n, 8):
            B = groups(n, d)
            highest = max(highest, len(B))
            for _ in range(8):
                G = rng.choice(B)
                terms = [op.grid(int(q), rng.choice(eq[v])) for q, v in G]
                coeffs = [
                    Q(prod(w), op.GRID ** (len(G) - 1))
                    for w in zip(*terms, strict=True)
                ]
                cs = [
                    Q(
                        10000 * sum(coeffs[i : i + 4])
                        + 19 * sum(coeffs[i + 4 : i + 8]),
                        20000 * op.GRID,
                    )
                    for i in range(0, 352, 8)
                ]
                h, b = rng.choice(labels(n, d))
                k = rng.choice(K)
                trial = sum(
                    abs(x) * v for x, v in zip(table[h, b, k][8:], cs, strict=True)
                )
                assert trial <= db[n, d, h, b, k]
                total += 1
    print("independent angular samples", total, "maximum sectors per knot", highest)


def audit_scalar():
    for n in range(24, 105, 4):
        for d in range(8, 129 - n, 8):
            for h in range(1, 9):
                assert fourier(n, d, h) >= wave(n, d, h)
    print("direct scalar upper evaluation verified")


def audit_tariff():
    bands, parts = quotes()
    angles = {
        (n, d): knots for n, d, knots in json.loads(Path("sectors.json").read_text())
    }
    sel = [
        (24, 8, 0, 78, 0),
        (64, 24, 360000, 78, 5000),
        (57, 56, 470000, 78, 1200),
        (64, 64, 860160, 78, 20000),
        (87, 24, 600000, 78, 10000),
        (104, 16, 760000, 78, 7500),
    ]
    from endpoints import combine, envelope, high, middle

    prices = {
        tuple(row[:5]): row[5:]
        for row in (
            list(map(int, x.split()))
            for x in Path("angles.out").read_text().splitlines()
        )
    }
    assert len(prices) == len(angles) * len(CHANNELS) * 6
    for n, d, h, s, r in sel:
        A = combine(
            middle(), high(h), envelope([(224 * t, v) for t, v in angles[n, d]])
        )
        for j in range(4):
            assert check_chord(bands, parts, j, s, r, D, A) == prices[n, d, h, s, r][j]
    print("sector price checks", 4 * len(sel))


if __name__ == "__main__":
    assert __debug__
    audit_angular()
    audit_scalar()
    audit_tariff()
