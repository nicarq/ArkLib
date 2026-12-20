from collections import defaultdict
from fractions import Fraction
from random import Random

Q = 2**32 - 99


def columns(period, signs, indices):
    n = 6 * period
    for k in indices:
        yield {k % n: 1, n + k % (11 * signs): -1}


def marginal(period, signs, existing, offered):
    pivots = {}

    def insert(raw):
        current = raw.copy()
        while current:
            p = max(current)
            if p not in pivots:
                t = current[p]
                assert abs(t) == 1
                pivots[p] = {k: w * t for k, w in current.items()}
                return True
            scale = current[p]
            for k, w in pivots[p].items():
                current[k] = current.get(k, 0) - scale * w
                if current[k] == 0:
                    del current[k]
        return False

    for v in columns(period, signs, reversed(existing)):
        insert(v)
    return sum(insert(v) for v in columns(period, signs, reversed(offered)))


def matrix_control():
    totals = defaultdict(int)
    for p in range(1, 22):
        for r in (1, 2, 4, 8):
            if p > 20 and r >= 4 or p > 13 and r == 8:
                continue
            base = [k for k in range(256) if 32 <= k < 128 or k >= 195]
            served = [k for k in range(256) if 153 <= k < 184]
            assert marginal(p, r, base, served) <= len(served) - 2
            for a in range(4):
                used = [k for k in range(256) if k // 64 == a and 4 <= k % 64 <= 11]
                free = [
                    k
                    for k in range(256)
                    if (k // 64 != a or k % 64 >= 53) and not 216 <= k < 224
                ]
                g = marginal(p, r, [k for k in free if k >= 16], used)
                if not a:
                    assert g == 0
                if g > 2:
                    assert marginal(p, r, [k for k in free if k >= 4], used) == 0
                totals[g] += 1
    print("independent elimination by target rank", dict(sorted(totals.items())))


def support_control():
    tests = []
    for a in range(4):
        delta = 88 if a < 2 else -88
        target = set(range(64 * a + 4, 64 * a + 12))
        tests.append(target | {j + delta for j in target})
    for z in range(256):
        rows = range(6 * z, 6 * z + 6 * 27)
        for group in tests:
            assert len({j // 256 for j in rows if j % 256 in group}) <= 1
    print("all possible response phases touch at most one charged row")


def periodic_multipliers():
    rng = Random(29)
    for period in (1, 2, 4, 8):
        s = rng.choices((-1, 1), k=period) * (1024 // period)
        assert len({tuple(s[128 * i : 128 * i + 128]) for i in range(8)}) == 1
        array = []
        for value in s:
            for t in range(11):
                array.append(("opening", value, t))
        for value in s:
            for u in range(11):
                for t in range(8):
                    array.append(("image", value, u, t))
        for r in range(60, 110):
            groups = {}
            for c in range(256):
                if r == 109 and c >= 128:
                    continue
                a = 8 * ((r - 60) * 256 + c)
                kind = array[a][0]
                key = (kind, c % (11 * period))
                val = array[a : a + 8]
                assert val == groups.setdefault(key, val)
        print("physical early openings and T0 slots periodic at", 11 * period)


def bits():
    rng = Random(1773)
    negatives = [rng.randrange(Q) for _ in range(256)]
    x = negatives * 8
    stream = [-((z >> b) & 1) for b in range(32) for z in x]
    for t in range(31):
        start = 512 + 2048 * t
        test = stream[start : start + 2048]
        first = [-((v >> t) & 1) for v in negatives]
        second = [-((v >> (t + 1)) & 1) for v in negatives]
        assert test == first * 6 + second * 2
    available = {k for k in range(4, 16)}
    for k in range(53):
        assert (k in available) == (8192 <= 2048 * k < 32 * 1024)
    print("plane-first bit schedule and F1 guess width pass")


def costs():
    assert (Q - 1) ** 10000 > 2**319999
    for r in (128, 256):
        assert 2 + 32 * r - 3 * (80 * r - 2048) < -20001
    assert 2 ** (31 * 256 + 255) < Q**256
    for d, b in (
        (5117, 0),
        (11255, 16384),
        (14841, 0),
        (9208, 16384),
        (13049, 0),
        (9208, 24576),
    ):
        num = (2 ** (4096 + d * 4) + 2 ** (2049 + (d // 2) * 8)) << (b + 63)
        assert num < (Q - 1) ** 2049
    total = Fraction(251, 250) * (
        Fraction(1, 2**20000) + Fraction(2, 2**255) + Fraction(10, 2**63)
    )
    assert total < Fraction(1, 2**59)
    print("all six integer ceilings pass, selected loss <2^-59")


if __name__ == "__main__":
    matrix_control()
    support_control()
    periodic_multipliers()
    bits()
    costs()
