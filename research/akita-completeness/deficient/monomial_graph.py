from collections import defaultdict
from fractions import Fraction as F
from math import lcm

Q = 1 << 32
q = Q - 99


def squared_norm(base, digits, drop, weighted):
    scale = lcm(*range(1, base + 1)) if weighted else 1
    points = {
        (a, b): (base - abs(a) - abs(b)) * scale // (base - abs(a) if weighted else 1)
        for a in range(1 - base, base)
        for b in range(1 - base, base)
        if abs(a) + abs(b) < base
    }
    corr = defaultdict(int)
    for (a, b), value in points.items():
        for (c, d), other in points.items():
            corr[a - c, b - d] += value * other
    residue = defaultdict(list)
    for (a, b), v in corr.items():
        residue[(-a) % base, (-b) % base].append((a, b, v))

    def count(k, l):
        table = {(drop * k, drop * l): 1}
        for _ in range(digits):
            nxt = defaultdict(int)
            for (a, b), v in table.items():
                for c, d, z in residue[a % base, b % base]:
                    nxt[(a + c) // base, (b + d) // base] += v * z
            table = nxt
        return table[k, l]

    limit = 2 * (base**digits - 1) // (base**digits - drop)
    result = sum(
        count(i, j) for i in range(-limit, limit + 1) for j in range(-limit, limit + 1)
    )
    return F(result, scale ** (2 * digits))


def direct(base, digits, drop):
    n = base**digits
    size = n - drop
    digs = [tuple(x // base**k % base for k in range(digits)) for x in range(n)]
    mapping = defaultdict(list)
    for a in range(n):
        for b in range(n):
            mapping[tuple(u - v for u, v in zip(digs[a], digs[b]))].append((a, b))
    raw = defaultdict(int)
    weighted = defaultdict(F)
    for group in mapping.values():
        for a, b in group:
            for c, d in group:
                assert a - b == c - d
                p = ((a - b) % size, (c - a) % size)
                raw[p] += 1
                weighted[p] += F(1, len(group))
    return [sum(v * v for v in x.values()) for x in (raw, weighted)]


if __name__ == "__main__":
    for r, n, c in [(2, 4, 3), (3, 3, 2), (4, 3, 5), (5, 2, 4)]:
        assert direct(r, n, c) == [
            squared_norm(r, n, c, weighted) for weighted in (False, True)
        ]
    print("four direct signed-grid checks passed")
    A = squared_norm(16, 8, 99, False)
    B = squared_norm(16, 8, 99, True)
    print("unweighted sum of squares", A)
    print("weighted sum of squares", B)
    collision_squared = A * B / (q**2 * Q**4)
    bound8 = F(Q, q) ** 8 * collision_squared
    assert bound8**128 * 2 ** (98 * 8) < 1
    assert bound8**256 * 2 ** (196 * 8) < 1
    shapes = 9 * 8 * 8 * 2048 * q
    assert shapes < 2**53
    cost = F(251, 250) * 10 * shapes * (F(48, 2**98) + F(2**94, 2**196))
    assert cost < F(1, 2**35)
    print("128 words below 2^-98, 256 below 2^-196, total below 2^-35")
