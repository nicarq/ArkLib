from fractions import Fraction as F
from math import ceil, comb


def one(kind):
    p = (
        (1063802, 420846, 68036, 5711, 229)
        if kind == "half"
        else (106426020, 42952731, 9155932)
    )
    fac = 10**6 if kind == "half" else 10**8
    return tuple(
        F(x, fac) - (F(1130349, 10**6) if i == 0 else 0) for i, x in enumerate(p)
    )


def power(p, x):
    return sum(c * x**i for i, c in enumerate(p))


def combine(x, y):
    return tuple(
        sum(comb(i, j) * x[j] * y[i - j] for j in range(i + 1)) for i in range(len(x))
    )


def grid(kind):
    rep = 64 if kind == "half" else 128
    nm = 25
    law = [int(i == 0) for i in range(nm)]
    for k in range(rep):
        unit = (1 if k % 4 == 0 else 2) * (128 // rep)
        law = combine(
            law, [sum((unit * d * d) ** i for d in range(-8, 8)) for i in range(nm)]
        )
    law = combine(law, [(-4816) ** i for i in range(nm)])
    p = one(kind)
    v = [1]
    r = []
    for j in range(7):
        r.append(
            sum(a * F(t, 400**k) for k, (a, t) in enumerate(zip(v, law)))
            / (16**rep * 2560**j)
        )
        v = [
            sum(v[b] * p[i - b] for b in range(len(v)) if 0 <= i - b < len(p))
            for i in range(len(p) + len(v) - 1)
        ]
    for i in range(3):
        r = combine(r, r)
    return r


def price(w, mom):
    return sum(a * m * (20 / w) ** j for j, (a, m) in enumerate(zip(p, mom))) * w


def spectral(w):
    spec = [
        F(224 * m, 400000)
        for m in [390656, 659910, 461232, 412203, 363817, 315534, 267366, 217111]
    ]
    g = sum(power(tuple(map(abs, one("half"))), x) for x in spec) / 2560
    return w * power(p, 20 * g / w)


p = tuple(
    F(i, 10**15) for i in (580796111909, 327846576866, 53922644222, 0, 0, 0, 1360907618)
)
whole = grid("whole")
half = grid("half")
for i in (1, 3, 5, 7, 9, 10, 12, 14, 16, 18, 20, 22, 24):
    w = F(i, 1000)
    print(
        i,
        *(ceil(price(w, tab) * 10**10) for tab in (whole, half)),
        ceil(spectral(w)).bit_length(),
    )
q = 4294967197
pr = F(1000421, 10**6)
unit = 10**9
rho = F(q, q - 99 * 1280)
old = F(95671, 10**10)
lo = F(59, 10000)
hi = F(16, 1000)


def derivative(w):
    return sum(
        (1 - j) * a * m * (20 / w) ** j for j, (a, m) in enumerate(zip(p, whole))
    )


assert (
    price(lo, whole) > old
    and derivative(lo) < 0
    and price(hi, whole) > old
    and derivative(hi) > 0
)
for k in range(10, 15):
    cut = F(k, 1000)
    scale = (1 - 10 * cut) / (1 - 10 * lo)
    first = F(518884, unit)
    base = (1 - 10 * hi) * p[0]
    whole_planes, extra_planes = 2392, 64
    err = pr * rho * 20 * p[1] * F(whole_planes + extra_planes, 2048 * 10**6)
    early = first + (scale**-5 - 1) * (first - base + err)
    last = (
        10
        * pr
        * (
            rho * max(price(w, half) for w in (cut, hi))
            + F(max(spectral(w) for w in (cut, hi)), 2**170)
        )
    )
    assert max(spectral(w) for w in (cut, hi)) < 2**111
    y = ceil(unit * (early + last)) + 8301
    H = ceil(2307 + F(200, 199) * (F(unit, 65536) + y + 1686358))
    print("floor, early, last, Y, H3", k, ceil(unit * early), ceil(unit * last), y, H)
