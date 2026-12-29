from fractions import Fraction as F
from functools import cache
from math import comb, factorial

from rawlaw import low, orders, raw, rho, root, sign

assert __debug__

M = 14336
TARGET = 304
GAMMA = (245872, 245872, 245872, 246144, 247167, 250215, 250694)
BINARY = (
    (347032, 644878, 1042989, 1533608, 2110948, 2770447, 3510093),
    (290, 1298, 3280, 6349, 10603, 16212, 23385),
)
COMPRESSED = (
    (1421449, 2044261, 2761900, 3601842, 4547257, 5589668, 6717157),
    (16191, 32819, 53711, 77490, 103304, 130612, 159050),
)
MIDDLE = (430, 777, 1213, 1736, 2340, 3022, 3778)
UPPER = {
    "a0": (2740, 3974, 5575),
    "a129": (3867, 6050, 8409),
    "a139": (3882, 5859, 7973),
    "a140": (4105, 6431, 8846),
}
DENSITY = {
    "z0": F(2**26),
    "T": rho**128,
    "A": rho**128,
    "Ar": 16 * rho**128,
    "Az": 16**5 * rho**128,
    "H": 16 * rho**128,
    "J": 16**3 * rho**128,
}


def ceil(q):
    return -(-q // 1)


@cache
def sparse(k, n):
    v = sum(
        F(
            comb(n, d)
            * comb(128 - n, 31 - d)
            * sum(comb(d, i) * (2 * i - d) ** (2 * k) for i in range(d + 1)),
            2 ** (98 + d),
        )
        for d in range(32)
    )
    moment = min(sign(k), root(v, k))
    return 224**2 * root(factorial(k), k) * (F(1, 2) + root(moment, 2) / 4) ** 2


@cache
def rows(k):
    i = orders.index(k)
    direct, z0, z1 = raw(k)
    cap = 224 * root(factorial(k), k)
    j = (root(direct, 2) + root(2 * 128 * cap, 2)) ** 2
    by_type = {
        "T": direct,
        "A": direct,
        "Ar": direct,
        "H": direct,
        "J": j,
        "z0": z0,
        "z1": z1,
        "b1": sparse(k, 128),
        "w1": sparse(k, 44),
        "h188": sparse(k, 32),
        "h189": sparse(k, 56),
        "a1": MIDDLE[i] * 1000,
        "f0": BINARY[0][i],
        "f1": BINARY[1][i],
        "s0": COMPRESSED[0][i],
        "s1": COMPRESSED[1][i],
        "F": 224 * cap,
        "G": 224 * cap,
        "S": 224 * cap,
    }
    if i < 3:
        by_type.update({x: v[i] * 1000 for x, v in UPPER.items()})
    else:
        by_type.update({x: M * cap for x in UPPER})
    by_type.update(
        {x: M * cap for x in ("Az", "C", "O", "B", "D", "W", "b0", "h0", "w0")}
    )
    return {j: ceil(F(GAMMA[i], 10**6) * v) for j, v in by_type.items()}


@cache
def deviation(loss, target=TARGET):
    if not loss:
        return (M, 0)
    return min((4816 + ceil(root(target, k) * low(k, loss)), k) for k in orders)


@cache
def ceilings(group, target=TARGET):
    if not group:
        return (0, 0, 0, 0, 0)
    loss = min((DENSITY[c] for c in group if c in DENSITY), default=None)
    d, i = deviation(loss, target)
    t, k = min(
        (ceil(root(target, k) * sum(rows(k)[c] for c in group)), k) for k in orders
    )

    m = ceil((root(t, 2) / 16 + root(56, 2)) ** 2)
    h = ceil(F(t, 120**2))
    return (d, min(M, m), min(M, h), i, k)


def unpack(G):
    groups = [{} for _ in range(1024)]

    def add(start, n, name):
        for cell in range(start, start + n):
            row, col = divmod(cell, 1024)
            assert row not in groups[col]
            groups[col][row] = name

    def response(c, f, g):
        add(48 * c, 16, f)
        add(48 * c + 16, 16, g)

    for g in G:
        for c in range(7 + 11 * (g - 1013), 18 + 11 * (g - 1013)):
            response(c, "z0", "z1")
    for c in range(129, 141):
        response(c, "a0" if 130 <= c <= 138 else f"a{c}", "a1")
    for c in (150, 151):
        response(c, "b0", "b1")
    for c in range(153, 185):
        response(c, "f0", "f1")
    for c in (188, 189):
        response(c, "h0", f"h{c}")
    for c in (190, 191):
        response(c, "s0", "s1")
    response(192, "f0", "f1")
    response(194, "w0", "w1")
    add(15 * 1024 + 416, 32, "O")
    r = 29 * 1024
    add(r + 64, 128, "T")
    add(r + 192, 32, "C")
    for p in range(224, 352):
        name = "A"
        if p % 16 >= 13 and G == (1013, 1014):
            name = "Az"
        elif p % 16 == 15:
            name = "Ar"
        add(r + p, 1, name)
    add(r + 400, 16, "B")
    add(r + 416, 16, "D")

    for i in range(32):
        add(r + 432 + 8 * i + 6, 2, "F")
    add(r + 688, 64, "G")
    add(r + 752, 8, "H")
    add(r + 760, 8, "J")
    add(r + 768, 64, "S")
    add(r + 832, 8, "W")
    return groups


@cache
def profile(G, target=TARGET):
    pos = unpack(G)
    caps = [ceilings(tuple(sorted(x.values())), target) for x in pos]
    return [
        tuple(sorted((caps[p], caps[p + 512])))
        for p in ((171 * j) % 512 for j in range(512))
    ]


def replay():
    from itertools import combinations

    from direction import coefficient, weight
    from pairgap import census

    for k, gamma in zip(orders, GAMMA, strict=True):
        assert coefficient(k, weight(k)[1]) <= gamma

    assert 171 * 3 % 512 == 1
    assert 128 * 2048 + 2 * 256 * 11 + 2 * 2048 * 11 + 2304 * 32 == 188 * 2048 + 1536
    assert 1536 + 11 * 128 == 2048 + 56 * 16
    assert 11 * 64 == 44 * 16
    for g in combinations(range(1013, 1024), 2):
        allowed = census(g, True)[0]
        for i, x in enumerate(unpack(g)):
            assert all(i in allowed[b] for b in x)
        assert len(profile(g)) == 512
    print(ceilings.cache_info())
    for key, loss in DENSITY.items():
        print(key, *deviation(loss))


if __name__ == "__main__":
    replay()
