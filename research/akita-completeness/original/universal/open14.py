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


def geometry(D, t=107):
    C = {
        j
        for j in D
        if 32 <= j // 16 < 254
        and j // 16 not in {*range(129, 141), 218, 219, 2 * t, 2 * t + 1}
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
        if len(B) >= 440:
            break
        B.update(j for j in range(16 * i, 16 * i + 16) if j in C and (j ^ 1) in C)
    taken = {k // 16 for k in B}
    outside = Counter(j % 16 for j in C if j // 16 not in taken)
    full = [i for i, n in Counter(j // 16 for j in C).items() if n == 16]

    def top(j):
        return any(((t * 256 - 16768 + j) * 8 + i) % 11 == 10 for i in range(8))

    slots = {k: set() for k in range(32, 254)}
    for j in C:
        if j // 16 not in taken and 2 <= j % 16 < 14:
            slots[j // 16].add(j % 16)
    valid = {j for j, v in slots.items() if any(a + 1 in v for a in v)}
    H = sorted((j for j in slots if j >= 141), key=lambda j: (-len(slots[j]), j))
    L = sorted(
        (j for j in slots if j < 126 and j % 64 >= 4), key=lambda j: (-len(slots[j]), j)
    )
    E = set()
    for j in H:
        E.add(j)
        if sum(len(slots[k]) for k in E) >= 350:
            break
    X = B | {16 * j + i for j in E for i in slots[j]}
    assert len(C) >= 1725 and len({j & ~8 for j in C}) >= 1029
    assert min(outside[i] for i in range(16)) >= 62
    assert len(full) >= 40 and sum(not top(i) for i in full) >= 9
    full.sort(key=lambda i: (top(i), i))
    assert sum((j ^ 8) not in B for j in B) <= 24
    assert len(X - B) >= 350
    low = {j for j in C if j // 16 < 126}
    high = {j for j in C if j // 16 >= 141}
    assert len(low) >= 447 and len({j & ~8 for j in low}) >= 283
    assert len(high) >= 1080 and len({j & ~8 for j in high}) >= 600
    EL = []
    for b in [0, 1]:
        Y = set()
        for i in L:
            if i // 64 == b:
                Y.update(16 * i + z for z in slots[i])
                if len(Y) >= 16:
                    break
        assert len(Y) >= 16
        EL.append(Y)
    assert len(valid - E - {j // 16 for y in EL for j in y}) >= 62
    v = sorted(j for j in X if j // 1024 == 2 and j % 2 == 0 and j + 1 in X)[:100]
    w = sorted(
        (j for j in X if j // 1024 == 3 and j >= 196 * 16),
        key=lambda j: (j - 1024 in X, j),
    )[:100]
    assert len(v) == len(w) == 100
    return (
        B,
        X - B,
        EL,
        X - {k + i for k in v for i in (0, 1)},
        X - set(w) - {k - 1024 for k in w},
        C - {j for j in C if j // 16 in full[:40]},
    )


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
                ((107 * 256 - 16768 + j) * 8 + i) % 11 == 10
                for j in range(32, 254)
                if j not in {*range(129, 141), 218, 219}
            )
            for i in range(8)
        )
        <= 22
    )
    assert 220 - 20 * 8 == 60
    opening = sum(
        4 * p(4 * (60 * r - 511 * r // 256) - 64 * r + 32) for r in range(1, 257)
    )
    price = 2**32 * central(32) ** 62
    price += 2 * sum(
        min(1, Fraction(comb(16, s) * comb(8 * s, 31), 2**98))
        * central(2 * (s // 2)) ** 62
        for s in range(4, 17)
    )
    for r in range(1, 2049):
        m = (
            62
            if r < 241
            else 60
            if r <= 600
            else 40
            if r <= 850
            else 33
            if r <= 1100
            else 30
        )
        cost = m * r if r <= 1100 else 30 * 2048
        form = 32 * r if r <= 1100 else 0
        N = (32768 + form + 240 + 3) // 4
        extraP = 1024 if r >= 601 else 0
        total = (1725 - 976) * 128 - 511 - extraP - cost
        projected = (
            (1029 - 488 - 24) * 128 - 511 - extraP - cost
            if r <= 1100
            else (1029 - 488 - 160) * 128 - 511 - extraP - cost // 2
        )
        assert 2 * total - 65536 - form >= 240
        assert min(projected, total - N) >= N
        if r < 241:
            extra = 128 * 128 + 4096 + 511 + 1536
            assert 2 * (total - extra) - 65536 - form >= 240
            assert min(projected, total - N) - extra >= N
            for a, b, k, d in [(1048, 568, 20, 1790), (447, 283, 0, 768)]:
                assert 2 * (a * 128 - k * 2048 - d - cost) - 65536 - form >= 240
                assert 4 * (b * 128 - k * 2048 - d - cost) - 32768 - form >= 240
        if r >= 2:
            R = m * r - (5119 if r >= 601 else 6143 if r >= 241 else 0)
            tops = 22 * r if r <= 600 else (m - 9) * 256
            bits = max(2 * R, (8 * R - 2 * tops) // 3) - 32 * (2 * r - 1)
            assert bits >= 190
            price += 4 * p(bits)
    assert all(4 * (64 * h * 16 - 256) - 2048 * h >= 1024 for h in (1, 2))
    assert 4 * 64 * 100 - 32 * (511 + 256) >= 1000
    for h in (1, 2):
        for r in range(257):
            assert (
                400 * max(abs(128 * h - r), 64 * h - 12) - 32 * (64 * h + 2 * r) >= 7000
            )
    assert 2**24 * p(1000) + p(178) + p(737) + 2 * 924 * (
        opening + 4096 * price
    ) + 2**34 * p(240) < p(174)
    print("A1 and T1 cut price below 2^-174")


if __name__ == "__main__":
    verify()
