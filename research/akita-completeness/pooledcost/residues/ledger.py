from collections import defaultdict
from fractions import Fraction as F
from math import comb

Q = 2**32 - 99
N = 44


def kernel():
    a = F(7, 54)
    c = F(19, 200)
    p = F(3 * 8**10, Q)
    q = F(7 * 8**9, Q)
    start = -(Q - 1) // 2
    stop = (Q + 1) // 2
    off = 4 * (8**10 - 1) // 7
    lo, hi = -(8**10) - off, 2 * 8**10 - off
    assert start <= lo < hi <= stop
    length = 8**9
    assert (
        sum(
            start <= i and i + length <= stop
            for i in range(lo - 16 * length, hi + 16 * length, length)
        )
        == 31
    )
    for i in range(9):
        for j in range(3):
            assert (1 - c) ** (i + j) >= p * (1 - a) ** (i + j) + q * (
                1 - a
            ) ** i + 1 - p - q
    b = sum(comb(N, t) * (-c) ** t * F(comb(2 * t, t), 4**t) for t in range(N + 1))
    assert b == sum(
        comb(N, 2 * t)
        * comb(2 * t, t)
        * (1 - c / 2) ** (N - 2 * t)
        * (c / 4) ** (2 * t)
        for t in range(N // 2 + 1)
    )
    assert b**4 * 2**7 < 1
    print("44th moment below 2^(-7/4)")


def groups(b):
    full = {j for j in range(256) if 64 * b <= 3 * j and 3 * j + 2 < 64 * (b + 1)}
    cells = set(range(64 * b // 3, (64 * b + 63) // 3 + 1))
    words = defaultdict(dict)
    for i in range(1024):
        for g in range(8):
            for t in range(11):
                slot, chunk = divmod(g * 11 + t, 8)
                r, j = divmod(16768 + 11 * i + slot, 256)
                if j in cells:
                    words[i, g][t] = (r, j, chunk)
    assert len(cells) == 22 and len(words) == 744
    assert len({i for i, g in words}) == 128
    assert all(len({r for r, j, h in v.values()}) == 1 for v in words.values())
    hits = {p for v in words.values() for p in v.values()}
    rows = {r for r, j, h in hits}
    assert len(rows) == 44
    assert hits == {(r, j, h) for r in rows for j in cells for h in range(8)}
    whole = sum(
        len(v) == 11 and all(j in full for r, j, h in v.values())
        for v in words.values()
    )
    assert len(full) in (20, 21) and whole == 32 * len(full) - 40
    return len(full), whole


def suffix():
    raw = [
        ("Q", 256, 11),
        ("A", 2048, 11),
        ("B", 256, 88),
        ("Dhigh", 256, 11),
        ("B", 2048, 32),
        ("D", 256, 32),
        ("Fhigh", 128, 11),
        ("Hhigh", 128, 11),
        ("F", 128, 32),
        ("H", 128, 32),
        ("Ghigh", 64, 11),
        ("Ihigh", 64, 11),
    ]
    entries = []
    for key, n, repeat in raw:
        assert n % 8 == len(entries) % 8 == 0
        entries += [(key, x) for x in range(n)] * repeat
    assert len(entries) == 57546368 - 28032 * 2048 == 67 * 2048 - 384
    out = {}
    for b in (6, 7, 8, 9):
        start = (64 * b // 3 - 128) * 2048
        end = ((64 * b + 63) // 3 - 127) * 2048
        read = entries[start:end]
        shape = {key for key, _ in read}
        expected = {
            6: {"Q", "A", "B"},
            7: {"B", "Dhigh"},
            8: {"B", "D", "Fhigh", "Hhigh", "F"},
            9: {"F", "H", "Ghigh", "Ihigh"},
        }
        assert shape == expected[b]
        fixed = {6: 0, 7: 0, 8: 256, 9: 512}[b]
        last = shape - {"Q", "B", "D"}
        if b == 9:
            last -= {"F", "H"}
        cost = {
            key: n - int(key.endswith("high") or key == "A")
            for key, n, _ in raw
            if key in last
        }
        d = fixed + sum(cost.values())
        a = fixed + max(
            sum(len(range(r, c, 8)) for c in cost.values()) for r in range(8)
        )
        assert all(pos % 8 == k % 8 for k, (_, pos) in enumerate(read))
        out[b] = (a, d)
    assert out == {6: (256, 2047), 7: (32, 255), 8: (304, 638), 9: (528, 638)}
    return out


def bits(j, h, a, d, defect, one):
    if one:
        original = 128 * j - 1024 - 8 * defect
        loss = 20 * h
    else:
        original = 256 * j - 2112 - 16 * defect
        loss = 32 * h
    g = original - a
    c = 1024 * defect + d
    return max(0, (N * g - loss - 20 * c) * 7 // (8 * N))


def main():
    kernel()
    assert (32 + 8) // 2 == 20 and pow(8, 1, Q) != 0
    assert all((r + 64) % 8 == r for r in range(8))
    costs = suffix()
    print(
        "block J full shift extra | both one | maximum label defect for 97 bits on both, 14 on one"
    )
    results = []
    for b in range(12):
        j, h = groups(b)
        a, d = costs.get(b, (0, 0))
        exps = [
            (bits(j, h, a, d, t, False), bits(j, h, a, d, t, True)) for t in range(257)
        ]
        assert all(x >= y >= 0 for x, y in exps)
        assert all(x <= y for x, y in zip(exps[1:], exps))
        best = max(t for t, (x, y) in enumerate(exps) if x >= 97 and y >= 14)
        print(b, j, h, a, d, *exps[0], best)
        results.append(exps[0])
        if b not in costs:
            x, y = exps[0]
            assert 4096 - 2 * x <= -161 and 2049 - 2 * y <= -161
    assert min(x for x, _ in results) >= 1400
    assert min(y for _, y in results) >= 166
    print("all exact-rank clean marginals within 2^-81")


if __name__ == "__main__":
    main()
