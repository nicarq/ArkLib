import json
from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path

assert __debug__
root = Path.cwd()


def read(path):
    return (root / path).read_text()


def lines(path, *values):
    text = read(path)
    for s in values:
        assert s in text, (path, s)


def evidence():
    lines(
        "certificate/audit.log",
        "statement 0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0",
        "original data and tariff verified",
        "physical tuples 167042",
        "colex layers 30 directional moments 14",
        "angular certificates 436 sorted points each 12082785",
    )
    lines("certificate/phase-audit.log", "verified grid intervals 48832")
    lines(
        "certificate/classes.log", "class counts [17598, 9620, 9472, 7711, 2902, 1529]"
    )
    lines(
        "billing/audit-hull.log",
        "upper planes and primal matches 1925 feasible triples 188282",
    )
    lines("billing/checked-low.log", "improved 150174")
    lines(
        "billing/projection.log", "all linear 21330", "T1 grid spectral square 46244792"
    )
    lines(
        "billing/audit-layout.log",
        "reconstructed layouts 96 individual high positions 49152",
    )
    lines(
        "billing/audit-means.log",
        "mean rows 35 pair tests 293475 gains [9165, 9254, 9250, 9278, 7832]",
    )
    lines("billing/levels.log", "exception ceiling in 10^-18 215081771")
    lines(
        "billing/window-check.log",
        "quadratic windows 12672 direct one-lane evaluations 24",
    )
    lines(
        "billing/events.log",
        "marked polynomial checks 438507",
        "F0 integer checks 771420",
    )
    assert read("billing/class-table.json") == read("certificate/class-table.json")
    print("calculation checks present")


def means():
    C = 1024 * 14336
    g = 7549488
    e = Q(1, 2**41) + 2 * Q(comb(64, 3), 2**35)
    a = Q(1441 * 1442, 2**30) + Q(1, 2**25)
    l = (C - g + Q(1000421, 10**6) * (e * g + 191856 * a)) * Q(5000000001, 5000000000)
    z = Q(9833414917, 2 * 10**6) * 1024
    assert [ceil(l), ceil(z), ceil(l) + ceil(z)] == [7130966, 5034709, 12165675]
    lines(
        "billing/mean-scan.log",
        "minimum (7133696,",
        "minimum (7549488,",
        "middle 5034709 joint mean 12165675",
    )
    knots = [
        tuple(map(int, line.split()[:3]))
        for line in read("certificate/knots.log").splitlines()
    ]
    assert [z[0] for z in knots] == list(range(0, 128, 4))
    assert all(new <= old for t, old, new in knots)
    assert knots[0][2] == 9833414917
    prices = [(224 * t * 512, Q(new * 512, 10**6)) for t, old, new in knots] + [
        (28672 * 512, Q(0))
    ]
    rows = json.loads(read("billing/events.json"))
    assert len(rows) == 20
    for r, lo, mid, joint, *v in rows:
        p = Q(r)
        a, b, c, d = map(Q, v)
        assert 0 < p <= 1 and b > 0 and d >= 0 and (c, d) in prices
        assert c * p + d == min(s * p + t for s, t in prices)
        assert [lo, mid, joint] == [
            ceil(a + b / p),
            ceil(c + d / p),
            ceil(a + c + (b + d) / p),
        ]
        assert (lo - a) * p >= b and (joint - a - c) * p >= b + d
        if p == Q(1, 10):
            assert joint == 21985299 and a <= 10968033 and b <= Q(57526188, 1000)
            assert c <= 9175040 and d <= Q(126696372, 1000)
        if p == Q(1, 10**6):
            assert lo == 13396228 and a <= 13242065 and b <= Q(1541626, 10**7)
    print("mean ceilings", ceil(l), ceil(z), ceil(l) + ceil(z), "event rows", len(rows))


def response():
    lines(
        "billing/audit-prices.log",
        "integer chord checks 48 profiles per price 6",
        "coefficient offers 2640 physical vertex checks 56347200",
    )
    lines(
        "billing/final.log",
        "full 242",
        "preliminary 389984",
        "reserve 7590107",
        "final 309 ((127284054418,",
        "integrated (10645216482, Fraction(49, 16), 127291644525, 189291644690)",
    )
    s = Q(49, 16)
    S = 512 * 10**9
    alpha = Q(3, 5)
    beta = Q(37, 25000)
    g = S - alpha * 509958579976
    raw = 127284054418 + 7590107
    floor = 62000000000
    budget = Q(5000000001, 5000000000) * (raw + floor) + (S + floor) * Q(220, 10**12)
    assert ceil(budget) == 189291644690 and raw == 127291644525
    assert s >= 3
    expected = Q(200, 199) * 5 / g * (S - (alpha + beta) * (S + floor - budget) / s)
    assert ceil(expected * 10**9) == 10645216482
    print("actual reached charge ceiling in billionths", ceil(expected * 10**9))


def comparisons():
    lines("comparison/check.log", "comparison only 1650060 482554")
    lines(
        "comparison/hybrid.log",
        "two old low maxima, first and hybrid laws below 1e-12",
        "excluded groups 32 eligible five-image positions 86 used 84",
        "hybrid comparison only 544679",
    )
    assert read("comparison/hybrid.log").count("low event upper checks 20") == 3
    lines("packed/audit.log", "994076 11017333897 10605398986")
    lines(
        "packed/check.log",
        "mass ppb 4647707 lower mean 1021393904 post-credit 300542554 lower fee ppb 733049",
    )
    print("synthetic fee floors in billionths", 1650060, 482554, 544679, 733049)


if __name__ == "__main__":
    evidence()
    means()
    response()
    comparisons()
    print("verified arithmetic and records")
