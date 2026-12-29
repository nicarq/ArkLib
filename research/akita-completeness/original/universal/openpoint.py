from collections import Counter
from fractions import Fraction as Q

from cut12 import keep
from divisor import bit, existing, q, size
from pairbound import ORDINARY
from phasegain import cost, gains, price
from phasetable import schedule
from scorewide import ONE, exp2up

assert __debug__


def groups():
    assert (109 * 256 + 128) * 2048 < 57546368 <= (109 * 256 + 195) * 2048
    parts = {}
    letters = set()
    for p in range(1024):
        rows = []
        for r in range(12):
            a = 1024 * r + p
            c, y = divmod(a, 48)
            if y >= 16 or c in range(128, 195):
                continue
            assert 0 <= c < 256 and (c, y) not in letters
            letters.add((c, y))
            rows.append(r)
        j = (3 * p + 1) % 512
        parts.setdefault(tuple(rows), Counter())[
            int(j >= 80) + int(j >= 240), int(p < 192 or p >= 704)
        ] += 1
    assert {r: sum(v.values()) for r, v in parts.items()} == {
        (0, 3): 48,
        (0, 3, 9): 304,
        (1, 4, 10): 336,
        (2, 5, 11): 336,
    }
    assert len(letters) == 16 * (256 - 67)
    return parts


def phase(parts, b, r, s=Q(3, 10)):
    d = gains(b)
    raw = Q(0)
    for part, cs in parts.items():
        m = len(part)
        t = s * sum(cs.values()) / 1024
        u = Q(7, 5) if m == 3 else Q(1)

        def targets(rho, t=t, cs=cs):
            return tuple((rho * r[j] * d[k] / t, n) for (j, k), n in cs.items())

        raw += t * (cost(targets(1 / u), 1) + cost(targets(u), m - 1)) / 2
    return raw


def budget():
    parts = groups()
    total = Q(0)
    previous = 0
    for (b, (_, _, c, _)), n in zip(schedule.items(), ORDINARY, strict=True):
        r = tuple(Q(v, 10**6) for v in c)
        old = price(b, r, Q(3, 10))
        new = phase(parts, b, r)
        factor = Q(exp2up(max(0, new - old)), ONE)
        total += min(1, 15 * bit(previous)) * bit(n) * factor
        previous = b
        print(b, float(new), float(factor), flush=True)
    endpoint, prior = existing()
    total += 15 * bit(previous)
    mass = 4 * (total + bit(343)) + endpoint + prior
    print("relative to 2^-136", float(mass * 2**136))
    assert mass < Q(754, 1000) * bit(136)


def stars():
    excluded = set(range(129, 141)) | {151, 152} | (set(range(184, 195)) - {191})
    for r in range(12):
        columns = [
            c
            for c in range(255)
            if 48 * c // 1024 == (48 * c + 15) // 1024 == r and c not in excluded
        ]
        assert len(columns) >= 9
        targets = columns[-9:] if r == 6 else columns[:9]
        pos = set()
        for c in targets:
            t = next(t for t in range(66, 109) if (256 * t + c - 16768) % 11 == 0)
            p = 256 * t + c
            assert 16768 <= p < p + 1 < 28032 and p not in pos
            pos.add(p)
    fail = (
        bit(200)
        + bit(400)
        + 2 * 12 * 8 * Q(101, 100) * bit(180)
        + 2 * 8 * 8 * 9 * Q(2**6, 16**12) ** 8
        + 4 * bit(178)
        + 12 * 8 * Q(2**6, 16**12) ** 8
    )
    assert fail < bit(171)


def edges():
    assert size == q**4
    for i in (1, 2, 4, 8):
        n = sum(keep(k) for k in range(64 * i, 64 * i + 64))
        assert n >= 56
    costs = []
    for s in range(1, 6):
        a, b = sorted([2**s, 2 ** (6 - s)])
        costs.append((1 + a * b) * bit(16 * (a - 1) * (b - 2)))
    mixed = 11 * 16 * 128 * 64 * max(costs)
    single = 11 * 16 * 128**2 * (1 + 64**2) * bit(16 * 62)
    high = 8 * 16**2 * 128 * size * Q(1, q**7)
    adjacent = 3 * 4 * 128 * (1 + 64**2) * bit(16 * 54)
    assert 4 * (mixed + single + high + adjacent) + bit(160) < bit(74)


if __name__ == "__main__":
    stars()
    edges()
    budget()
