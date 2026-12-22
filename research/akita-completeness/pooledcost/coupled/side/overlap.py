from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from pathlib import Path
import sys
from lowprofile import SEL

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "lowcost"))
from tailsingle import error


def count():
    single = {i: {(33 * i + 3 * u) % 64 for u in range(11)} for i in range(64)}
    windows = {r: {(28 + 8 * r + t) % 64 for t in range(8)} for r in range(8)}
    early = {u: {(3 * c) % 64 for c in range(u, u + 32)} for u in [152, 153]}
    assert all(len(S) == len({t % 32 for t in S}) == 32 for S in early.values())
    assert all(len(S) == 11 for S in single.values())
    for i in range(1024):
        assert {
            (48 * ((16768 + 11 * i + u) % 256) % 1024) // 16 for u in range(11)
        } == single[i % 64]
    for r in range(109):
        assert {(15808 + 128 * r + t) % 1024 // 16 for t in range(128)} == windows[
            r % 8
        ]
    for a, b in product(range(8), [152, 153]):
        assert len(windows[a] - early[b]) >= 3 - (a == 0)
    common = set(range(8))
    for b in range(7):
        possible = {(16768 + 11 * i) // 256 % 8 for i in range(128 * b, 128 * b + 128)}
        assert all(
            (16768 + 11 * i) // 256 <= 108 for i in range(128 * b, 128 * b + 128)
        )
        common &= possible
    assert not common
    for d in range(1, 5):
        best = [64] * 3
        for chosen in combinations(range(4), d):
            for signs in product(range(2), repeat=d):
                w = set().union(*(windows[r + 4 * s] for r, s in zip(chosen, signs)))
                assert len(w) == 8 * d
                for f in early.values():
                    for run in single.values():
                        z = w | run
                        a = len({x % 32 for x in z})
                        b = len(z - f)
                        c = len({x % 32 for x in z - f})
                        assert a >= max(11 + 5 * d, 8 * d)
                        assert b == c and b >= 3 * d - 1
                        best = [min(x, y) for x, y in zip(best, [a, b, c])]
        print(
            "active residues, minimum groups with a mark, minimum outside F, minimum paired outside F",
            d,
            *best,
        )
    for r in range(4):
        w = windows[r] | windows[r + 4]
        assert len(w) == 16
        for f in early.values():
            for run in single.values():
                assert len(w | run) >= 24 and len(w - f) == 8


def means():
    assert (error(1, 1), error(1, -1)) == (26, 1)
    fail = F(218, 2**289)
    cancel = F(1, 2**128)
    cap = 0
    for full in (False, True):
        low = 7148 if full else 6906
        extra = 0 if full else 7737 - 6906
        for d in range(1, 5):
            g = max(11 + 5 * d, 8 * d)
            n = 3 * d - 1
            w = 8 * d
            if full and d == 1:
                g, n, w = 24, 8, 16
            saving = g * (low - 4842) + n * (14336 - low) + w * 25
            pre = F(14336 + low) + F(extra - saving, 32)
            cap = max(cap, pre)
            print(
                "all eight, d, marked groups, opposite groups, T1 groups, raw ceiling before rare events",
                full,
                d,
                g,
                n,
                w,
                pre,
            )
    assert cap + 28672 * (cancel + fail) < 19766
    print(
        "raw average low ceiling with exceptional branches, reached ceiling",
        ceil(cap + 28672 * (cancel + fail)),
        ceil(SEL * (cap + 28672 * (cancel + fail))),
    )


if __name__ == "__main__":
    count()
    means()
