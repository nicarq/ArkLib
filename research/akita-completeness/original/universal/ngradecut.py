import json
import sys
from collections import Counter

from ncjoint import D, W, coeff, run
from ngradetail import bands, bits, cprice, knots, merge, slopes


def restrict(m, b):
    return min(149, 163 - b - m)


def trim(cp, true, b, top, limit):
    cap = (top * top - 11500**2) * W
    bins = Counter()
    ceiling = [0] * 151
    for m in range(1, 108):
        q = restrict(m, b)
        capm = min(cap, true[q][m - 1]) if q > 0 else 0
        t = m - int(m == 107)
        for j in range(1, 150):
            ceiling[j] = max(ceiling[j], min(capm, cp[j][m - 1]))
            bins[ceiling[j]] += 1 << (256 - t - j)
        ceiling[150] = max(ceiling[150], capm)
        bins[ceiling[150]] += 1 << (256 - t - 149)
    assert sum(bins.values()) == 1 << 256
    rem = limit << 64
    out = Counter()
    for x, w in sorted(bins.items(), reverse=True):
        if not rem:
            break
        out[-(-x // (4 * 10**8))] += min(w, rem)
        rem -= min(w, rem)
    return out


def side_data(side, b, c):
    u = cprice(side, b, c)
    v = cprice(side, b, c, True)

    def costs(key):
        rows, counts = merge(side, b, c, 2, key)
        return run(rows, 11500, counts=counts)

    cp = costs(False)
    true = costs(True)
    z = {}
    for n, m in bands:
        d = trim(cp, true, b, m, u[n])
        z[n] = [sum(w * coeff(t, s) for t, w in d.items()) / 2**256 for s in slopes]
    prior = {}
    for cutoff in (10, 20, 35, 50, 70, 100, 120, 150, 200):
        val = 0
        for m in range(1, 108):
            q = max(
                [0] + [r for r in range(1, 150) if true[r][m - 1] <= 4 * cutoff * 10**9]
            )
            val += 1 << (256 - q - m + int(m == 107))
        prior[cutoff] = D(val) / 2**256
    print("side", side, b, "M", *[bits(D(v[n]) / 2**192) for n in knots])
    return D(c) / 2**b, v, prior, z


def both(b):
    cases = [(29, 1)] if not b else [(23, 10), (29, 5)]
    out = [side_data(a, b, c) for a, c in cases]
    print(
        "b",
        b,
        "M",
        *[bits(sum(w * v[n] / 2**192 for w, v, _, _ in out)) for n in knots],
        flush=True,
    )
    print(
        "b",
        b,
        "S",
        *[bits(sum(w * u[t] for w, _, u, _ in out)) for t in out[0][2]],
        flush=True,
    )
    print("b", b, "s", *slopes)
    tab = {}
    for n, m in bands:
        v = [bits(sum(w * t[n][i] for w, _, _, t in out)) for i in range(len(slopes))]
        tab[n] = v
        print("b", b, n, m, *v, flush=True)
    with open(f"ngradecut-{b}.json", "w") as f:
        json.dump(tab, f)


if __name__ == "__main__":
    for b in map(int, sys.argv[1:]):
        both(b)
