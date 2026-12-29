from fractions import Fraction

assert __debug__
q = 2**32 - 99
W0 = set(range(4))
W1 = set(range(53, 64))


def late(t):
    return {
        (64 * u + j - 988) // 8
        for j in t
        for u in range(23, 30)
        if 64 * u + j - 988 < 880
    }


def opening(t):
    return {u * 32 + j // 2 for j in t for u in [14, 15] if u * 32 + j // 2 < 494}


def columns(t):
    return {(64 * u + j) // 3 for u in range(12) for j in t}


def native(t, c):
    return (256 * t + c - 16768) // 11


assert 29 * 1024 + 53 * 16 >= 30536
assert 29 * 1024 + 4 * 16 == 29888 - 128
assert opening(W0) == {448, 449, 480, 481}
assert late(W0).isdisjoint({96, 97, 109})
assert late(W1).isdisjoint({109, 93, 94, 95})
assert {64 + j // 2 for j in range(58, 64)} == {93, 94, 95}
assert columns(W1).isdisjoint(range(129, 141))
sources = {77, 78, 79, 80, 81, 82, 85}
assert sources.isdisjoint(late(W1))
assert sources.isdisjoint({64 + j // 2 for j in W1})
for t in [93, 94, 95, 96, 97]:
    assert 256 <= native(t, 0) <= native(t, 255) < 1024
for r in range(12):
    W = {j for j in W1 if (64 * r + j) % 3 == 0}
    C = {(64 * r + j) // 3 for j in W}
    assert len(C) >= 3
    assert not C & {(64 * v + j) // 3 for j in W for v in range(12) if v != r}
    assert all(256 <= native(t, c) < 1024 for t in sources for c in C)
W = set(range(60, 64))
for r, c in zip(range(24, 29), [128, 5, 3, 1, 43]):
    t = 8 * r - 116
    assert {64 * r + j - 988 for j in W} == set(range(8 * t, 8 * t + 4))
    assert {64 + j // 2 for j in W}.isdisjoint({t})
    assert (256 * t + c - 16768) % 11 == 0
    assert 256 <= native(t, c) < 1024
    assert not columns(W) & set(range(c, c + 11))
    assert c + 11 <= 256
    print("hashed block", r, t, c, native(t, c))
choices = (
    8,
    7,
    7,
    8,
    8,
    7,
    7,
    7,
    8,
    10,
    10,
    10,
    7,
    10,
    10,
    10,
    7,
    7,
    6,
    6,
    7,
    7,
    6,
    6,
    8,
    8,
    10,
    7,
    8,
    8,
    10,
    10,
)
faces = {
    6: (36, 38, 44, 46),
    7: (32, 34, 40, 42),
    8: (48, 50, 56, 58),
    10: (20, 22, 28, 30),
}
used = set()
for j in range(512):
    if 208 <= j < 224:
        continue
    r, b = divmod((512 * choices[j // 16] + j - 3312) // 8, 10)
    assert r in {*range(12), 14, 15, *range(24, 29)} and b >= 4
    used.add((r, b))
assert len(used) == 62
for u, columns in faces.items():
    face = {j for j in range(512) if 2 * (j // 16) in columns}
    assert len(face) == 64 and all(choices[j // 16] == u for j in face)
    assert all({j ^ 2**a for j in face} == face for a in [0, 1, 2, 3, 4, 6])
    assert not face & set(range(208, 224))
assert 2 * 32**2 < q and 31**2 < 1024
bits = 28 * 512 + 447 * 10 + 2048
assert 3 * 7200 - bits == 746
assert q**1024 > 2 ** (bits + 11000)
assert 2 ** (2 * 16000) < q**1024
assert 2 * (8 * 384 - 2558) - 32 * 9 == 740
assert Fraction(1, 2**737) + Fraction(2, 2**178) + Fraction(2**30, 2**746) < Fraction(
    1, 2**176
)
print("checked all high slots, windows and four faces")
