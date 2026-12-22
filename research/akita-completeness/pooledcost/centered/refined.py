from contextlib import redirect_stdout
from io import StringIO
from math import comb

from cubic import report as previous
from reduction import revised as old
from tariffs import ev, multiply

from reference import (
    PPB,
    F,
    bill,
    cache,
    ceil,
    cost,
    earlier,
    h,
    half,
    p,
    prices,
    profile,
    quad,
    whole,
    whole_density,
)


def convolve(a, b):
    return tuple(
        sum(comb(i, j) * a[j] * b[i - j] for j in range(i + 1)) for i in range(len(a))
    )


@cache
def moments(kind, i, n):
    grid = half if kind == "half" else whole
    total = sum(grid)
    step = 2 if kind == "half" else 1
    values = prices[i][::step]
    assert len(grid) == len(values)
    center = ceil(F(sum(v * x for x, v in zip(grid, values)), total))
    terms = [(v - center, x) for x, v in zip(grid, values) if x]
    values = tuple(F(sum(x * v**k for v, x in terms), total) for k in range(n + 1))
    assert -1 < values[1] <= 0
    for _ in range(3):
        values = convolve(values, values)
    return values


@cache
def mixed(kind, w, placement, n):
    z = (1,) + (0,) * n
    for i in placement:
        z = convolve(z, moments(kind, i, n))
    return [m * (h / w) ** j for j, m in enumerate(z)]


def expand(a, t):
    return [
        sum(x * comb(i, j) * t ** (i - j) for i, x in enumerate(a) if i >= j)
        for j in range(len(a))
    ]


root = tuple(
    F(x) for x in ("-.000381", "-.00116", ".0646", ".081", "-1.219", "-.664", "4.649")
)
sq = [F(3, 10) * x for x in multiply(root, root)]
coeffs = [p] + [cost] * 13 + [cost * 2]
for i, x in enumerate(sq):
    coeffs[i] += x


def check():
    assert p >= cost / 2 and cost <= F(62, 10000)
    rem = sq[:]
    rem[10] += F(31, 1000) * F(4, 5) ** 4
    rem[11] -= F(62, 1000) * F(4, 5) ** 4
    assert min(expand(rem, F(1, 2))) > 0
    for name, a, b in [
        ("rising", 5 * (1 - p) + 5 * cost, 5 * p - 4),
        ("upper", F(269, 40), 1 - F(269, 40) * F(99, 100)),
    ]:
        z = coeffs[:]
        z[0] -= b
        z[1] -= a
        t = expand(z, F(4, 5))
        assert min(t[2:]) > 0
        for j in range(800, 900):
            y = F(j, 1000)
            left = ev(z, y)
            slope = sum(i * c * y ** (i - 1) for i, c in enumerate(z) if i)
            assert left > 0 and left + slope / 1000 > 0
        assert min(expand(z, F(9, 10))) > 0
        print(
            "positive offer above", name, "tested on 100 support points and upper ray"
        )


@cache
def known(kind, w, placement):
    x = mixed(kind, w, placement, 14)
    total = sum(a * b for a, b in zip(coeffs, x))
    assert total > p
    return w * whole_density * total


def total():
    check()
    slots, w = profile()
    gain = F(0)
    for key, opts in slots.items():
        _b, kind, _k = key
        if kind == "res":
            continue
        init = max(old(kind, w[key], x) for x in opts)
        opt = max(min(old(kind, w[key], x), known(kind, w[key], x)) for x in opts)
        gain += earlier * (init - opt)
    return gain


from itertools import combinations

from cubic import compare, lowest

from reference import (
    BLOCKS,
    coeff,
    count,
    d,
    density,
    dotpoly,
    eps,
    eta,
    exact,
    lanes,
    mag,
    mass,
    polypowers,
)


def curve(L, t):
    u = F(4, 3) / ((1 + L) * (1 + t) ** 2)
    a = 2 * L * t + (1 + L) * t * t
    b = L * t * t
    assert u >= 0 and L <= F(9, 8) and a <= F(1, 2) and F(1, 16) - a / 4 - b >= 0
    return [u * b / 4, 1 + u * (a / 4 - b), F(4, 3) - u * (a + F(1, 4)), u]


@cache
def improve(w, i):
    ref, fee, full, prior, paired = compare(w, i)
    s = h / (1000 * w)
    L = min(F(9, 8), F(ceil(-8 * s * lowest(i) * 20), 20))
    assert -8 * s * lowest(i) <= L
    a = coeff(i)[0]
    X = polypowers(a, 3)
    vals = [
        (s**j * dotpoly(exact, x), s**j * dotpoly(mass, x, True), (s * mag(a)) ** j)
        for j, x in enumerate(X)
    ]
    base = curve(F(9, 8), 0)
    opts = [(ref + fee, ref, fee, full, paired, F(9, 8), F(0))]
    for t in (F(1, 100), F(3, 50)):
        u = curve(L, t)
        assert min(u) >= 0
        changes = [
            cost * sum((a - b) * v for a, b, v in zip(u, base, terms))
            for terms in zip(*vals)
        ]
        mean = ref + w * density * changes[0]
        links = paired + changes[1]
        freq = full + changes[2]
        if earlier * freq > d * prior or freq > 2**75 or 2 * links > 48:
            continue
        extra = w * (eps * freq + 2 * eta * links)
        assert mean >= w * density * (p + F(9, 5) * quad[0])
        assert fee + w * (eps * changes[2] + 2 * eta * changes[1]) == extra
        opts.append((mean + extra, mean, extra, freq, links, L, t))
    _, new, upd, N, R, L, t = min(opts)
    return new, upd, N, R, L, t


def summary():
    gain = total()
    print("known saving trillionths", int(gain * 10**12))
    with redirect_stdout(StringIO()):
        standard = previous()
    slots, w = profile()
    pairs = {
        (w[key], i) for key, opts in slots.items() if key[1] == "res" for (i,) in opts
    }
    for u, i in sorted(pairs):
        _current, _, mass0, links, L, t = improve(u, i)
        print(
            "band",
            i,
            "weight",
            u,
            "L",
            L,
            "t",
            t,
            "full",
            ceil(mass0),
            "linked times million",
            ceil(links * 10**6),
        )
    known = windows = endpoints = 0
    for key, opts in slots.items():
        b, kind, k = key
        if kind != "res" or b not in (15, 29, *range(23, 29)):
            continue
        old = max(compare(w[key], i)[0] for (i,) in opts)
        options = [improve(w[key], i) for (i,) in opts]
        new = max(u[0] for u in options)
        assert new <= old
        if b in (15, 29):
            endpoints += earlier * (old - new)
        else:
            known += earlier * (old - new)
            windows += 10 * earlier * w[key] * max(u[2] for u in options)
    assert ceil(windows) <= 30537415881180805870270
    print("weighted window full bound", ceil(windows))
    savings = 0
    for b in BLOCKS:
        r = 9 - count(b)
        prices = []
        for values in {tuple(sorted(x)) for x in combinations(lanes(b), r)}:
            corresponding = []
            for j, v in enumerate(values):
                key = b, "res", j
                old, fee, *_ = compare(w[key], v)
                new, updated, *_ = improve(w[key], v)
                cap = d * max(bill("res", w[key], x)[0] for x in slots[key])
                corresponding.append(
                    (cap - earlier * (old + fee), cap - earlier * (new + updated))
                )
            prices.append(tuple(sum(sorted(t)[: r - 4]) for t in zip(*corresponding)))
        diff = min(x[1] for x in prices) - min(x[0] for x in prices)
        assert diff >= 0
        savings += diff
    print(
        "improvement in trillionths 36 windows, 20 successes, 22 responses",
        *(int(x * 10**12) for x in (known, endpoints, savings)),
    )
    delta = gain + known + endpoints + savings
    print("total improvement trillionths", int(delta * 10**12))
    bound = standard - delta
    amount = ceil(PPB * bound)
    print("joint upper reference ppb", amount, "remaining", 4000000 - amount)
    scale = F(200, 199) * 512 * PPB * h * F(5, 3)
    for excess in (0, 25000, 50000, 75000, 100000):
        quote = F(amount + excess, PPB)
        k = 1 + (quote - p) / cost
        limits = []
        for shift in (0, 10000, 20000, 30000, 40000, 45000, 50000):
            r = ((4000000 - amount - excess) / scale - k * shift) // (5 * earlier)
            if r >= 0:
                assert (
                    amount + excess + scale * (shift * k + 5 * earlier * r) <= 4000000
                )
                limits.append((shift, r))
        print("sufficient raw ppb at image excess ppb", excess, limits)
    return bound


if __name__ == "__main__":
    summary()
