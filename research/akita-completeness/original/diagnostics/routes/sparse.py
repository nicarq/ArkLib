import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import e

assert __debug__
_PRICES = {
    0: (90, (252920570, 27997336, 18278017, 453445457, 260958380, 15455303, 12461288, 62862506)),
    224: (90, (262252600, 29622787, 19128066, 467756541, 269461031, 16355073, 12742098, 64133615)),
    14336: (75, (1644601796, 486549613, 212209013, 1785240816, 1305409099, 277249884, 205798150, 261324208)),
    14560: (70, (1659578681, 488625302, 206807857, 1820946135, 1329269992, 284606499, 210904177, 284381776)),
    28672: (50, (5664032800, 993267757, 1122164942, 4862670355, 1795816980, 1778736295, 760722824, 776059422)),
}


def _layout(band):
    start = 256 * 3 * 16 + 110 * 4 * 8
    stop = start + 110 * 16 * 8
    active = [r for r in range(30) if r * 1024 < start or (r + 1) * 1024 > stop]
    assert active == [*range(16), 29]
    assert 2 * 2400 * 128 <= band * 1024 * 128
    assert 256 * 2048 <= band * 1024 * 128
    pieces = [0] * (6 * 512)
    for r in active:
        pieces[r * 8:r * 8 + 2] = [14336, 224]
        i = 240 + 8 * (10 * r + band)
        pieces[i:i + 8] = [14336] * 8
    assert all(pieces[j::512].count(0) >= 4 for j in range(512))
    return Counter(sum(pieces[j::512]) for j in range(512))


def _run():
    e._moments()
    prices = {}
    for d, (tilt, weights) in _PRICES.items():
        base, prices[d] = e._intercept(e._guide(11, d), tilt, weights, 17)
        print(d, base, prices[d])
    for band in range(5, 10):
        counts = _layout(band)
        cost = Q(sum(n * prices[d] for d, n in counts.items()), 512 * 10**9)
        print(band, counts, cost, float(cost), float(cost / (1 - Q(47198061, 10**10))))
    assert _layout(5) == {0: 350, 14336: 141, 224: 13, 28672: 4, 14560: 4}
    assert Q(sum(n * prices[d] for d, n in _layout(5).items()), 512 * 10**9) <= Q(988, 1000)
    assert Q(988, 1000) / (1 - Q(47198061, 10**10)) <= 1 - Q(1, 140)


def _rank_costs():
    early = 2048 + 9 * 512
    outer = early + 5 * 17 * 128 + 256
    both = early + 512 + 110 * 2048 + 2048 + 5 * 512 + 512 + 9 * 17 * 128 + 4 * 128
    assert (outer, both) == (17792, 257664)
    assert 40 + min(9 * 131072, 4 * 131072 + outer, both) == 257704

    from itertools import product
    trials = list(product(range(3), repeat=2))

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y, strict=True)) % 3

    for matrix in product(trials, repeat=2):
        for tail in trials:
            def image(x, t):
                return tuple((dot(row, x) + c * t) % 3 for row, c in zip(matrix, tail, strict=True))

            corrections = {x: t for x in trials for t in range(3) if image(x, t) == (0, 0)}
            correction = {x: (corrections[x] if any(tail) else 0) for x in corrections}
            assert len(correction) * len({image(x, t) for x in trials for t in range(3)}) == (
                9 * len({image((0, 0), t) for t in range(3)}))
            for base in range(3):
                v = image((0, 0), base)
                admitted = [x for x in correction if dot(v, x) == 0]
                assert 3 * len(admitted) >= len(correction)
                for x in admitted:
                    t = (base + correction[x]) % 3
                    assert image(x, t) == v and (t - correction[x]) % 3 == base
    print("checked 729 reduced projected kernels and 2187 base fibers")


if __name__ == "__main__":
    _run()
    _rank_costs()
