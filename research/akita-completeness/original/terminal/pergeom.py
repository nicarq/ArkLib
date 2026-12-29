from fractions import Fraction as F
from itertools import combinations
from math import comb, log2

from tentiles import Q, face, main, strong, weak

assert __debug__
unit = F(1, 2**12)
support = [sum(1 << (t % 11) for t in range(66, 109) if t % 8 == b) for b in range(8)]
for b in range(4):
    assert not support[b] & support[b + 4]
    if b == 1:
        continue
    rows = [support[k] for k in (1, 5, b, b + 4)]
    for m in range(1, 16):
        z = 0
        for i in range(4):
            if m >> i & 1:
                z ^= rows[i]
        assert z


def cohort(j):
    r = j % 3
    return (((512 * r + j) // 3 - 448) // 128) % 4


def common(A, n):
    loss = F(0)
    for S in range(1, 512):
        if S & 56:
            continue
        if not S & (n - 1 if n == 128 else 511):
            g = S & -S
            assert g in (128, 256)
            for anchor in (0, 1):
                good = 0
                for j in range(126):
                    if not j & 48:
                        continue
                    v = j + (1 - anchor) * g
                    w = j + anchor * g
                    if v % 3 in A and (w % 3 not in A or 1 in (cohort(v), cohort(w))):
                        good += 1
                assert good >= 31
                loss += 31 * unit**30
            continue
        N = {}
        for j in range(n - 2):
            if j % 3 in A and j & 48:
                N[j & S] = N.get(j & S, 0) + 1
        t = sum(N.values()) - max(N.values())
        k = len(N) - 1
        assert t > k
        loss += len(N) * comb(t, k) * unit ** (t - k)
    return loss


def algebra(A):
    n = 384 if len(A) == 1 else 128
    P = n // 64
    d = unit ** (2 * len(A))
    for j in range(n - 2):
        for r in A:
            if (512 * r + j) % 3:
                continue
            for b in A:
                for u in range(j):
                    if (512 * b + u) // 3 % 128 == (512 * r + j) // 3 % 128:
                        raise AssertionError
    for j in range(0, n, 8):
        for r in A:
            i = (r - j) % 3
            assert i + 5 < 8
    for k in range(3, 9):
        for t in range(2):
            count = sum(1 for b in range(64) if (b >> (k - 3)) % 2 == t)
            assert count == 32
            cols = {j // 128 for j in range(512) if j >> k & 1 == t}
            c = max(
                sum(
                    (j >> k) & 1 == t and j % 3 in A
                    for j in range(128 * h, 128 * h + 126)
                )
                for h in cols
            )
            assert c >= 20
    a = (12 * d**3 + 9 * d**4) ** (P // 2) + 3 * (4 * d**3 + d**4) ** (P // 2)
    a += 3 * d ** (2 * P) + (d**2 + d**3) ** P
    a += common(A, n) + 6 * unit**19
    return a, d ** (8 * P - 1), unit**19


costs = [algebra(A) for i in (1, 2, 3) for A in combinations(range(3), i)]


def check():
    density = F("2.02")
    a, b, c = [density * max(x) for x in zip(*costs)]
    print([round(log2(x.denominator) - log2(x.numerator), 3) for x in (a, b, c)])
    assert max(strong, a) < F(1, 2**137)
    assert F(7, Q) + max(c, face) < F(1, 2**110)
    assert 5 * max(b, weak) * 2**192 < F(1, 2**155)
    assert main + F(Q, Q - 2) ** 3 * (F(48, Q * (Q - 2)) + F(15, Q**2)) + F(
        1, 2**192
    ) + F(8, Q - 2) / 2**137 < F(1, 2**188)
    assert F(8, Q - 2) + F(1, 2**192) < F(1, 2**124)


if __name__ == "__main__":
    check()
