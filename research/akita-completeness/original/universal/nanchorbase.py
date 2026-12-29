import json
import sys
from collections import Counter
from math import ceil

from nanchor import geo, knots, onecap
from ncall import num as callnum
from ncjoint import w as weight
from nfixedcp import B, D, cache, choices, num, probs

assert __debug__


def single(n, k, j):
    key, a, mu, binary, det = k
    factor = choices(sum(key[3:5]) - 2)[j][1]
    dt = 3211264 * a + 12544 * mu + 50176 * binary
    dl = 1432804 * a + 7168 * mu + 28672 * binary

    def one(b):
        @cache
        def point(i, g):
            t = onecap(key, b, n, j, i, g)
            if t is None:
                return (D(0), D(0))
            t, s, l, x = t
            args = t + dt, s + 3211264 * det, l + dl, x + dl + 1432804 * det, n
            return factor * num(*args), factor * callnum(*args)

        def test(g, stop):
            C = 1008000000 if stop else 1
            best = D(C) / 2**161

            def check(lo, hi):
                nonlocal best
                z = min(D(C), point(hi, g)[stop]) * probs((lo * g) // 8) / 2**256
                if z <= best:
                    return
                if hi <= lo + 1:
                    best = z
                    return
                mid = (lo + hi) // 2
                check(lo, mid)
                check(mid, hi)

            check(-25, (648 * 8 + g - 1) // g)
            return D("1.04") * best

        return tuple(ceil(test(g, stop) * 2**192) for g in (5, 6, 7) for stop in (0, 1))

    return list(zip(*(one(b) for b in B)))


def calc(R, side):
    geo0 = [geo(k, R, [side]) for k in range(512)]
    groups = Counter(geo0)
    print(R, side, len(groups), flush=True)
    counts = [sum(weight(t) for t, g in enumerate(geo0) if g == k) for k in groups]
    data = {}
    with open(f"npow{side}-{R}.json") as f:
        old, _, ref = json.load(f)
    assert json.dumps(old) == json.dumps(geo0)
    for n in knots:
        data[n] = [single(n, k, 2) for k in groups]
        data[n] = [
            [[min(v, w) for v, w in zip(x, y)] for x, y in zip(u, a)]
            for u, a in zip(data[n], ref[str(n)])
        ]
        onecap.cache_clear()
        print(n, flush=True)
    with open(f"nanc{side}-{R}.json", "w") as f:
        json.dump([geo0, counts, data], f)


if __name__ == "__main__":
    for pair in sys.argv[1:]:
        side, r = map(int, pair.split("-"))
        calc(r, side)
