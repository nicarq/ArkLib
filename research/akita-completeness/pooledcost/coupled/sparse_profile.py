from fractions import Fraction as F
from math import ceil, factorial, isqrt
import itertools

C = 14336
A = 103000
B = 224
Z = 0
hchoices = {1: 4, 2: 6, 3: 7, 4: 8}


def tailcap(i):
    if 432 <= i < 752 or 768 <= i < 832:
        return B, 8 * B
    if i >= 840:
        return Z, Z
    return C, A


def caps(p, selected):
    h = hchoices[len(selected)]
    U = R = 0
    wh = 0
    for idx in range(p, 30720, 512):
        if idx < 12288:
            if idx // 16 % 3 == 2:
                u = 224 * h * h
                r = min(8 * u, A)
            else:
                u = C
                r = A
        elif idx < 15808:
            row = (idx - 12288) // 32
            u, r = (C, A) if row % 4 in selected or row == 109 else (0, 0)
        elif idx < 29696:
            row = (idx - 15808) // 128
            u, r = (8200, 38000) if row % 4 in selected else (0, 0)
            wh += u > 0
        else:
            u, r = tailcap(idx - 29696)
        U += u
        R += r
    assert wh in (0, 27, 28)
    return U, R, bool(wh)


def norm_up(r):
    a = F(14, 100000) * r
    k = ceil(F(189, 155) * (F(1774, 1000) * a + 11))
    s = isqrt(ceil(F(189, 155) ** 2 * (a * a + 121)) - 1) + 1
    return k, s


def rows(d):
    return max(
        sum(r % 4 in A for r in range(109)) + 1
        for A in itertools.combinations(range(4), d)
    )


def overflow(d):
    if d == 4:
        return F(0)
    u = 256 * hchoices[d] + 120
    x = F(u * u, 2 * 31 * 16 * rows(d))
    return 2 * 524288 / sum(x**k / factorial(k) for k in range(130))


def summary():
    out = []
    for d in range(1, 5):
        vals = [
            caps(p, A) for A in itertools.combinations(range(4), d) for p in range(512)
        ]
        for w in [True, False] if d < 4 else [True]:
            u = max(u for u, r, c in vals if c == w)
            r = max(r for u, r, c in vals if c == w)
            out.append((d, w, u, r, *norm_up(r)))
    return out


if __name__ == "__main__":
    for d in range(1, 5):
        print(
            "residues, max active rows, high cap and failure",
            d,
            rows(d),
            hchoices[d],
            float(overflow(d)),
        )
    for vals in summary():
        print(vals)
