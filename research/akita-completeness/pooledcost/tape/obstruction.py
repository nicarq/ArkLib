q = 2**32 - 99
rows = [(1024 * b - 15808) // 128 for b in range(24, 29)]
assert rows == [68, 76, 84, 92, 100]


def touched(r):
    return sorted({(256 * r + j - 16768) // 11 for j in range(256)})


labels = [0] * 1024
for idx, i in enumerate(touched(76)[:10]):
    labels[i] = idx + 1


def pattern(c):
    return [int(j < 256 and j % 11 == c) for j in range(2560)]


patterns = [pattern(c) for c in range(11)]
for m in patterns:
    for j in range(0, len(m), 5):
        v = sum(128**u * m[j + u] for u in range(5))
        assert 0 <= v < (q - 1) // 2
        for u in range(5):
            d = (v + 64) % 128 - 64
            assert d == m[j + u]
            v = (v - d) // 128
        assert v == 0
    assert not any(m[256:])
assert [p[:11] for p in patterns] == [
    [int(i == j) for j in range(11)] for i in range(11)
]
assert {labels[i] for i in touched(68)} == {0}
assert {labels[i] for r in rows for i in touched(r)} == set(range(11))
alpha = (256 * 68 - 16768) % 11
for j in range(256):
    i, u = divmod(256 * 68 + j - 16768, 11)
    assert labels[i] == 0 and u == (j + alpha) % 11
print("fixed admitted 11 types, no tail, S1 rows", rows)
print("labels 1 through 10 assigned at indices", [i for i in range(1024) if labels[i]])
print(
    "T1[68] = sum over c of T0[class c] times digits(T0[class 0]) slot (c +",
    alpha,
    ") mod 11",
)
print("TV from uniform of 128 words conditional on these local labels = 1 - q^(-128)")
