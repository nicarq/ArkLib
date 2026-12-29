from fractions import Fraction as Q

import steppedmiddle as base
from certificate import P
from dual import A, root
from mixedmiddle import projected, pullback

assert __debug__


def check_edges(late):
    edges = [2, 1, 1, 2] if late == 5 else [2, 0, 2, 0, 2]
    assert sum(edges) == 6
    masses = [x + y for x, y in zip([0] + edges, edges + [0], strict=True)]
    assert all(v * (3 if i % 2 == 0 else late - 3) == 6 for i, v in enumerate(masses))


def score(full, d, gap):
    total = 0
    for a, n, c in base.groups():
        late = 5 + (1 <= a <= 4)
        check_edges(late)
        ms = ((7 + (a < 4),) if full else ()) + (3, late - 3)
        v = 0
        for t in range(2 * d + 1):
            z = base.term(ms, n, c, t, d)
            if t:
                for taps in (8, 16, 32):
                    if taps * t > 128:
                        continue
                    y = projected(ms, n, c, t, d, taps)
                    er = pullback(48 - n // 4 - gap, t, taps) * base.term(
                        (late,), n, c, t, d
                    )
                    z = min(z, y + base.ceiling(er))
            v += z
        total += root(1001 * v, 1000 * P * 4**d, d)
    return total


if __name__ == "__main__":
    base.verify_inputs()
    assert Q(2**32, 2**32 - 99) ** 6144 < Q(1001, 1000)
    for full, d, gap, centibits in [
        (False, 2, 0, 329),
        (False, 2, 10, 275),
        (True, 6, 0, 1836),
        (True, 6, 10, 1832),
    ]:
        u = score(full, d, gap)
        p = Q(u, 10600 * (1728**2 - A)) ** d
        assert (p + Q(1, 2**150)) ** 100 < Q(1, 2**centibits)
        print(full, d, gap, u, centibits, flush=True)
        if full and gap == 0:
            q = Q(u, 10600 * (2056**2 - A)) ** d
            assert (q + Q(1, 2**150)) ** 100 < Q(1, 2**2202)
            print("at 2056", u, "above 22.02 bits", flush=True)
