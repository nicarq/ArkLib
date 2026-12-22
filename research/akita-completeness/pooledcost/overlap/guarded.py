from fractions import Fraction as F
from math import ceil, comb, prod

from erased import b0, exponent
from multipliers import FIELD, STEP, Q, boxes, table, units
from pairs import PENALTY
from rotation import dimensions, loss


def substitution(delta, k, goal):
    s, _, d = dimensions(15, delta, k)
    assert d == 2558 and s == 566 + delta - 22 * k
    single = delta - 2 * k
    t = (8 * s - d) // 2
    guard = ceil(F(2250 + 10 * goal + 854 * single, 20))
    assert 0 < guard <= t
    a = PENALTY ** (4 * single)
    projective = (Q**8 - 1) // (Q - 1)
    common = 2 * projective * a * (F(1, 4**guard) + F(Q + 1, 4**t))
    cost = d + guard - 1
    distinct = F(4 * Q**16, 4 ** (8 * s - cost)) * a
    v = F(Q**16, 4 ** (4 * s)) * a
    assert 0 < v < 1
    higher = 4 * 4**cost * v**2 / (1 - v)
    return common, distinct, higher


def kernels():
    boxes()
    n = [5, 11, 5, 7, 7, 7, 7, 7, 7, 7, 3]
    p = [F(k * 8**i, Q) for i, k in enumerate(n)]
    c = [F(499, 500) * sum(p[j + 2 :]) for j in range(8)] + [F(733, 1000)] * 2
    c = [a * F(7, 54) for a in c]
    assert all(0 < a < 1 for a in c) and 16 < Q
    b = [
        sum(comb(16, j) * (-a / 4) ** j * comb(2 * j, j) for j in range(17)) for a in c
    ]
    assert all(0 < a < 1 for a in b)
    return F(ceil(2**64 * prod(b)), 2**64), F(
        ceil(F(2**64, 1) / prod(1 - a for a in c)), 2**64
    )


def restricted(quota):
    alphabet = {(u - STEP * v) % Q for u in (-1, 0, 1) for v in (-1, 0, 1)}
    roots = {u * pow(u - v, -1, Q) % Q for u in alphabet for v in alphabet if u != v}
    assert len(alphabet) == 9 and len(roots) <= 28
    lost = F(12 * len(roots), FIELD)
    penalty = 2 ** ceil(F(167 * quota, 1000))
    base = F(0)
    minimum = 10**9
    for row in range(96, 109):
        if row == 98:
            continue
        for index, t in enumerate(table(row)):
            total = 16 * sum(t.values())
            minimum = min(minimum, total)
            top = max(t.values())
            red = 0
            for n in range(2, 7):
                h, w = 2**n, 2 ** (12 - n)
                direction = 9**h * units(total - top * w)
                seen = (h + w - 1) * (2 if index == 7 else 1)
                pivot = 4096 * units(total - top * seen)
                red += comb(12, n) * min(direction, pivot)
            base += 16 * (
                F(110, FIELD) + lost + penalty * ((FIELD - 1) * units(total) + 12 * red)
            )
    print(
        "linear roots, minimum millibits, erasure factor, mean exponent",
        len(roots),
        minimum,
        penalty.bit_length() - 1,
        exponent(base),
    )
    return lost, base


def opening(cap, moment, restore):
    dim = 11774 + 1024 * cap
    quota = (
        2 * (dim + 764) // 192 + 1,
        2 * (dim + 8 + 764) // 180 + 1,
        (2 * (dim + 11264) + 3 * 1529) // 192 + 1,
    )
    k = max(quota)
    assert k == quota[-1] and 192 * k > 2 * (dim + 11264) + 3 * 1529
    assert 192 * quota[0] > 2 * (dim + 764)
    assert 180 * quota[1] > 2 * (dim + 8 + 764)
    lost, base = restricted(k)
    guess = 3 * 192 * Q**3 * FIELD**8 * moment**185 * restore**k
    value = lost + 3 * base + F(480, Q**16) + guess
    print(
        "opening cap, quotas, guessed and all frequency exponents",
        cap,
        *quota,
        exponent(guess),
        exponent(value),
    )
    return exponent(value)


def main():
    assert Q == 2**32 - 99 and PENALTY == F(63, 100) * 2**22
    moment, restore = kernels()
    print("upper moment and restoration", moment, restore)
    for cap, goal, bits in [(9, 40, 107), (10, 40, 107), (11, 24, 107)]:
        early = [exponent(loss(b, cap)[2]) for b in (6, 7)]
        checks = [(delta, k) for delta in range(cap + 1) for k in range(delta // 2 + 1)]
        last = exponent(max(sum(b0(d, k)) for d, k in checks))
        fees = [substitution(d, k, goal) for d, k in checks]
        tax = exponent(max(map(sum, fees)))
        print(
            "cap, cases, B0 losses for blocks 6, 7-9, 15, 29",
            cap,
            len(checks),
            *early,
            tax,
            last,
        )
        print(
            "block 15 common, distinct, higher",
            *(exponent(max(x)) for x in zip(*fees, strict=True)),
        )
        assert min(*early, last) >= 160 and tax >= goal
        assert opening(cap, moment, restore) >= bits


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
