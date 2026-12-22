from collections import Counter
from fractions import Fraction as F
from itertools import product

Q = 2**32 - 99


def eliminate(rows, p):
    m = [x.copy() for x in rows]
    rank = 0
    columns = len(m)
    for j in range(columns):
        pivot = next((i for i in range(rank, columns) if m[i][j]), None)
        if pivot is None:
            continue
        m[rank], m[pivot] = m[pivot], m[rank]
        inverse = pow(m[rank][j], -1, p)
        v = [(x * inverse) % p for x in m[rank]]
        m[rank] = v
        for i in range(columns):
            if i != rank and m[i][j]:
                m[i] = [(x - y * m[i][j]) % p for x, y in zip(m[i], v)]
        rank += 1
    return rank, [r[-1] for r in m]


def classify(word, p, n):
    h, _ = eliminate([word[i : i + n] for i in range(n)], p)
    if h == n:
        return h
    for r in range(h, -1, -1):
        rank, coeff = eliminate([word[i : i + r + 1] for i in range(r)], p)
        if rank == r:
            break
    prefix = word[: 2 * r]
    for k in range(2 * r, 2 * n - 1):
        prefix.append(sum(x * y for x, y in zip(coeff, prefix[k - r :])) % p)
    error = next((k for k, (u, v) in enumerate(zip(prefix, word)) if u != v), len(word))
    assert error >= n + r - 1
    assert h == r + len(word) - error
    assert prefix[:error] + word[error:] == word
    return h


def exhaustive():
    for p, n in [(2, 7), (3, 5), (5, 4)]:
        counts = Counter(
            classify(list(word), p, n) for word in product(range(p), repeat=2 * n - 1)
        )
        assert sorted(counts) == list(range(n + 1))
        for h in range(n):
            assert counts[h] <= sum(p ** (h + r) for r in range(h + 1))
            assert sum(counts[t] for t in range(h + 1)) == p ** (2 * h)
        print("field, size, rank histogram", p, n, [counts[h] for h in range(n + 1)])


def charge(bits):
    ratio = F(Q * Q, 2**bits)
    assert ratio < 1
    return F(1004, 1000) * F(Q, (Q - 1) ** 2) * ratio / (1 - ratio)


def certify():
    assert pow(Q, 1024, 4096) == 1 and pow(Q, 512, 4096) != 1
    assert F(2**32, 2**32 - 99 * 129 * 1024) < F(1004, 1000)
    for d in range(7):
        floor = min(128 * (t + 1) - 24 * (t + d) for t in range(1, 129))
        assert floor == 232 - 24 * d
        bits = floor - 33
        cost = charge(floor)
        assert F(1, 2 ** (bits + 1)) < cost < F(1, 2**bits)
        print("extra big observations, rank margin, saved bits", d, floor, bits)
    lower = min(120 * (t + 1) - 24 * t for t in range(1, 129))
    assert lower == 216 and charge(lower) < F(1, 2**183)
    assert 8 * charge(232) < F(1, 2**196)
    print("lower planes only, all planes, eight separate failures", 183, 199, 196)


def placement():
    occupied = set()
    for i in range(128):
        reads = {}
        for j in range(2048):
            for digit in range(11):
                k = 88 * i + 11 * (j // 256) + digit
                assert k % 88 == 11 * (j // 256) + digit
                reads.setdefault(k, []).append(j % 256)
        assert len(reads) == 88
        assert all(x == list(range(256)) for x in reads.values())
        assert all(k not in occupied for k in reads)
        occupied.update(reads)
        for a in range(2):
            selected = [k for k in reads if k % 88 // 44 == a]
            assert sum(k % 11 < 10 for k in selected) == 40
            assert sum(k % 11 == 10 for k in selected) == 4
    assert occupied == set(range(1408 * 8))
    for b in range(8):
        start = (128 * 2048 + (256 + 2048) * 11) // 256 + 11 * b
        by_slot = Counter((start + j) // 8 for j in range(11))
        assert max(by_slot.values()) >= 6
        assert min(by_slot) >= 140 and max(by_slot) <= 151
        assert start == 140 * 8 + 3 + 11 * b
        print("slice, start in chunks, slot widths", b, start, sorted(by_slot.items()))


if __name__ == "__main__":
    certify()
    placement()
    exhaustive()
