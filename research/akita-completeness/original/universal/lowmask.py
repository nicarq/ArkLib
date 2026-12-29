from collections import Counter
from math import comb

from rich import cost

from middle import entropy, geometry, words

assert __debug__


def mask_budget():
    assert all(comb(128, i) % 2 == 0 for i in range(1, 128))
    assert 44 * 8 + 128 + 1 < 512
    assert 2 * 98 > 180
    assert 174 + 55 * 2 - 2 * 180 - 171 <= -240
    assert 174 + 110 - 499 <= -210
    assert sum(comb(44, i) for i in range(1, 4)) < 2**14
    assert 22 * 6144 == 135168
    assert all(
        entropy(t) + entropy(11 - t) == entropy(1) + entropy(10) for t in range(1, 11)
    )


def check_layout():
    for r in [0, 3]:
        rows = geometry(r)
        occ = Counter()
        for p, n in rows.items():
            for l, t in p:
                occ[t] += n
                assert 1 <= t <= 11 and l <= t <= l + 1
            assert sum(t for l, t in p) == 22
            assert (
                sum(words(t) * 32 - entropy(t) + 64 * 32 * (t < 11) for l, t in p)
                <= 12544
            )
            assert max(t for l, t in p) == 11 and len(p) <= 3
        assert all(occ[t] == 8 for t in range(1, 11))


def low_capacity(m, k):
    return 8 * sum(32 * (words(t) + 64) - max(0, entropy(t) - k) for t in range(1, m))


def four(d, m, k):
    assert 4 * min(entropy(m), 32768) > 5 * k + 6315
    for q in range(2, 7):
        h = q // 2 * entropy(m) + q % 2 * min(entropy(m), 32768)
        v = 5 * k + 6315 - h
        if v < 0 or m == 1 or 2 * v < (20 - q) * max(0, 5888 - k):
            continue
        assert 32 * d > 32768 * q + low_capacity(m, k) + v, (d, m, k, q)


def fewer(d, m, k):
    if m == 1:
        return
    for p in range(4):
        base = p * 12544 + low_capacity(m, k)
        assert 32 * d > base + (p + 1) * k + 6315
        if 32 * d > base + 135339 + p * k:
            continue
        if m == 2:
            assert k < 5888
            n = (k + 171) // (5888 - k) + 3 - p
            q = max(0, 20 - 2 * n)
            if q > 6 * p:
                continue
            v = [5888] * (2 * p) + [entropy(10)] * (2 * p) + [entropy(11)] * (2 * p)
            assert sum(v[:q]) > 2 * (135339 + p * k), (d, m, k, p, n, q)
        else:
            assert m == 3 and p == 3 and 2 * (entropy(2) - k) > k + 171, (d, m, k, p)
            assert 32 * d > p * 12544 + 135339 + p * k + low_capacity(2, k) + 2048 * 32


if __name__ == "__main__":
    mask_budget()
    check_layout()
    for a in range(1, 1 + (36909 + 4608) // 10):
        d = 10 * a
        k = cost(a) + 180
        m = next(t for t in range(1, 12) if entropy(t) >= 2 * k + 140)
        assert m <= 7
        four(d, m, k)
        fewer(d, m, k)
    print("one band for rows 0 and 3, without support or rank assumptions")
