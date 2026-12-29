from fractions import Fraction as F

from bridge import choices, faces, fresh
from together import entropy

assert __debug__
q = 2**32 - 99
M = set(range(208, 224))


def layout():
    high = set()
    for j in range(512):
        a = choices[4][j // 16]
        k = (512 * a + j - 3312) // 8
        r, b = divmod(k, 10)
        if j in M:
            assert a == 10
            assert all(2 * (j // 16) not in face for face in faces.values())
            assert [divmod((512 * i + j - 3312) // 8, 10) for i in range(7, 11)] == [
                (6, (j - 208) // 8),
                (12, 4 + (j - 208) // 8),
                (18, 8 + (j - 208) // 8),
                (25, 2 + (j - 208) // 8),
            ]
            assert 3072 <= 512 * 6 + j < 3312
            assert 5712 <= 512 * 11 + j < 5904
        else:
            assert r in fresh and b >= 4
            high.add(k)
    assert len(high) == 62
    for r, first in ((18, 20), (25, 76)):
        raw = [64 * r + j - 988 for j in range(64)]
        assert {i // 8 for i in raw} == set(range(first, first + 9))
        assert all(
            sum(i // 8 == z for i in raw) * 256 >= 1024 for z in range(first, first + 9)
        )
    assert 2 * 32**2 < q and q ** (1024 - 511 - 256) > 2**8200
    print("independent donor products", len(high), "remaining columns", len(M))


def late():
    assert 65 - 9 == 56
    addresses = [64 * 25 + j - 988 for j in range(64)]
    assert addresses == list(range(612, 676))
    assert [i - 8 * 82 for i in addresses if i >= 656] == list(range(20))
    assert [i - 8 * 55 for i in addresses if i < 656] == list(range(172, 216))
    for b in (2, 3):
        delta = 172 - 64 * b
        assert delta in (44, -20)
        assert all(
            i - 8 * 55 - 64 * b == j + delta for j, i in enumerate(addresses) if i < 656
        )
    assert len(range(34, 126)) > 56
    assert 222 - 12 - 56 - 64 - 1 - max(22 + 5, 42) == 47
    assert 2 * 47 * 1024 - 32 * (1024 + 256 + 511) > 38000
    d = 2048 + 511 + 511 + 2047 + 3 * 511 + 2 * 128
    assert d == 6906
    for s in (1, 2):
        n = 128 - 2 * 56 + 3
        bits = (8 // s) * (512 * n * s - d) - 32 * (128 * s + 511)
        assert bits >= 2128
        print("late rank surplus", s, bits)


def internal(t, c):
    lo = 8 * (256 * t + c - 16768)
    return max(0, 8 * (256 * t - 16768)) <= 11 * (lo // 11) and 11 * (
        (lo + 7) // 11 + 1
    ) <= min(8 * (256 * (t + 1) - 16768), 11 * 1024 * 8)


def response():
    entropy()
    rows = {66, 67, 68, 69, 70, 77, 96}
    assert rows.isdisjoint(
        set(range(71, 77)) | set(range(78, 96)) | set(range(98, 109))
    )
    W = range(39, 63, 3)
    src = set(range(141, 149))
    assert {(64 * 6 + u) // 3 for u in W} == src
    assert all((64 * 6 + u) % 3 == 0 for u in W)
    assert all(internal(t, c) for t in rows for c in src)
    omit = set(range(129, 141)) | src
    hide = {2 * t + i for t in rows | {109} for i in range(2)}
    assert {u for u in range(64) if (64 * 6 + u) // 3 in omit} == set(range(3, 63))
    C = (
        set(range(32, 254))
        - omit
        - hide
        - {64 * b + u for b in (0, 1) for u in range(3, 63)}
    )
    assert len(C) == 105 and {i for i in C if i < 128} == {63, 64, 65, 66, 127}
    assert all(64 * b + u not in omit | hide | C for b in (0, 1) for u in W)
    assert (
        all(internal(109, c) for c in range(63, 67))
        and len(C & set(range(34, 126))) > 2
    )
    high = {i for i in C if i >= 161}
    assert all(internal(65, c) for c in high) and len(high) > 56 + 1
    assert all(internal(t, c) for t in range(66, 109) for c in C)
    assert len(C) > 56 + 2 + max(22 + 5, 42)
    d = 2 * 511 + 2047 + 4 * 511 + 2 * 128
    assert d == 5369
    for s in (1, 2):
        bits = 7200 * len(W) - (8 // s) * (2 * 512 * s + d) - 32 * 128 * s
        assert bits >= 2360
        print("response rank surplus", s, bits)


if __name__ == "__main__":
    layout()
    late()
    response()
    assert F(1, 2**182) + F(1, 2**737) + F(2**32, 2**2128) < F(1, 2**181)
    assert F(1, 2**172) + F(1, 2**181) < F(1, 2**171)
