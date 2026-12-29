from collections import Counter
from fractions import Fraction
from math import comb

from beforef import J, checks
from beyond import Bits, Hs, L, Q

assert __debug__


def change():
    selected = [i for i in L if 129 <= i // 16 < 141][:40] + L[:40]
    assert len(set(selected)) == 80
    Hs[-1] = Q - Bits - set(range(752, 848)) - {i + j for i in selected for j in (0, 1)}


def geometry(D):
    C = {
        j
        for j in D
        if 32 <= j // 16 < 254 and j // 16 not in {*range(129, 141), 218, 219}
    }
    groups = sorted(
        (
            (sum(j in C and j + 1 in C for j in range(i * 16, i * 16 + 16, 2)), i)
            for i in range(141, 218)
        ),
        reverse=True,
    )
    B = set()
    for _, i in groups:
        if len(B) >= 456:
            break
        B.update(j for j in range(16 * i, 16 * i + 16) if j in C and (j ^ 1) in C)
    taken = {k // 16 for k in B}
    outside = Counter(j % 16 for j in C if j // 16 not in taken)
    assert len(B) >= 456 and min(outside[i] for i in range(16)) >= 61
    assert sum((j ^ 8) not in B for j in B) <= 34
    full = [i for i, n in Counter(j // 16 for j in C).items() if n == 16]

    def top(j):
        return any(((67 * 256 - 16768 + j) * 8 + i) % 11 == 10 for i in range(8))

    full.sort(key=lambda j: (top(j), j))
    assert len(full) >= 40 and not top(full[11])
    low = {j for j in C if j // 16 < 126}
    high = {j for j in C if j // 16 >= 141}
    for X, a, b in [(C, 1727, 1041), (low, 447, 283), (high, 1082, 644)]:
        assert len(X) >= a and len({j & ~8 for j in X}) >= b

    slots = {
        k: {j % 16 for j in range(16 * k, 16 * k + 16) if j in C}
        for k in range(32, 254)
    }
    for j in B:
        slots.pop(j // 16, None)
    X = {j: v & set(range(2, 14)) for j, v in slots.items()}
    valid = {j for j, v in X.items() if any(a + 1 in v for a in v)}
    H = sorted((j for j in X if j >= 141), key=lambda j: (-len(X[j]), j))
    L = [max((j for j in X if j // 64 == b), key=lambda j: len(X[j])) for b in range(2)]
    E = set()
    for j in H:
        E.add(j)
        if (
            sum(len(X[k]) for k in E) >= 354
            and sum(len(X[k]) for k in E if k < 192) >= 8
        ):
            break
    assert len(valid - E - set(L)) >= 61
    assert sum(len(X[k]) for k in E) >= 354 and min(len(X[k]) for k in L) >= 9
    EH = {16 * j + i for j in E for i in X[j]}
    EL = {16 * j + i for j in L for i in X[j]}
    return B, EH, EL, C - {j for j in C if j // 16 in full[:40]}


def p(k):
    return Fraction(1, 2 ** min(1000, k))


def central(n):
    v = [1]
    for _ in range(n):
        v = [sum(v[max(0, i - 3) : i + 1]) for i in range(len(v) + 3)]
    return Fraction(max(v), 4**n)


def verify():
    change()
    assert len([geometry(D) for D in checks(J)]) == 924
    assert (
        max(
            sum(
                ((67 * 256 - 16768 + j) * 8 + i) % 11 == 10
                for j in range(32, 254)
                if j not in {*range(129, 141), 218, 219}
            )
            for i in range(8)
        )
        <= 21
    )
    assert 228 - 21 * 8 == 60
    opening = sum(
        4 * p(4 * (60 * r - 511 * r // 256) - 64 * r + 32) for r in range(1, 257)
    )
    price = 2**32 * central(32) ** 61
    price += 2 * sum(
        min(1, Fraction(comb(16, s) * comb(8 * s, 31), 2**98))
        * central(2 * (s // 2)) ** 61
        for s in range(4, 17)
    )
    for r in range(1, 2049):
        m = (
            61
            if r < 211
            else 60
            if r <= 600
            else 40
            if r <= 700
            else 33
            if r <= 1170
            else 29
        )
        cost = m * r if r <= 1170 else 29 * 2048
        form = 32 * r if r <= 1170 else 0
        N = (32768 + form + 500 + 3) // 4
        extraP = 1024 if r >= 601 else 0
        total = (1727 - 992) * 128 - 511 - extraP - cost
        projected = (
            (1041 - 496 - 34) * 128 - 511 - extraP - cost
            if r <= 1170
            else (1041 - 496 - 168) * 128 - 511 - extraP - cost // 2
        )
        assert 2 * total - 65536 - form >= 500
        assert min(projected, total - N) >= N
        if r < 211:
            extra = 32 * 128 + 4096 + 511 + 1024
            assert 2 * (total - extra) - 65536 - form >= 500
            assert min(projected, total - N) - extra >= N
            for a, b, k, d in [(1082, 644, 21, 1534), (447, 283, 0, 512)]:
                assert 2 * (a * 128 - k * 2048 - d - cost) - 65536 - form >= 500
                assert 4 * (b * 128 - k * 2048 - d - cost) - 32768 - form >= 500
        if r >= 2:
            R = m * r - (4607 if r >= 601 else 5631 if r >= 211 else 0)
            tops = 21 * r if r <= 600 else (m - 12) * 256
            bits = max(2 * R, (8 * R - 2 * tops) // 3) - 32 * (2 * r - 1)
            assert bits >= 192
            price += 4 * p(bits)
    assert p(178) + p(737) + 2 * 924 * (opening + 4096 * price) + 2**34 * p(500) < p(
        174
    )
    print("A1 and T1 cut price below 2^-174")


if __name__ == "__main__":
    verify()
