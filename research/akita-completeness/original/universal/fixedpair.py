from fractions import Fraction as Q

from dshift import affected
from lastpair import internal, layout
from nearjoint import p

assert __debug__


def high():
    assert 4 * (336 * 64 - 30 * 128 - 2558 - 4088) - 4096 > 39000
    cost = Q(0)
    for r in range(1, 257):
        R = 8 * 384 * r - (512 * r // 128 if r < 64 else 512) - 2558
        cost += 2 * 4**8 * p(min(2 * R - 512 * r, 2000))
    assert cost < p(490)
    assert (2**32 - 99) ** 1024 > 2 ** (256 * 32 + 8 * 2558 + 4111)
    print("four high equations", float(cost * 2**490))


def pre():
    U = set(range(32, 254)) - set(range(129, 141)) - affected()
    assert len(U) == 198
    for t in range(66, 109):
        assert all(internal(t, c) for c in U)
    assert all(internal(65, c) for c in range(141, 254))
    assert all(internal(109, c) for c in range(34, 126))
    choices = 32 * (1024 + 256 + 511)
    s = [
        2 * ((113 - 56) * 1024 - 16000) - choices,
        2 * ((92 - 56 - 1) * 1024) - choices,
        2 * ((len(U) - 56 - 64 - 2 - 42) * 1024) - choices,
    ]
    assert min(s) > 12000
    print("interior corrections", s)


def overlap():
    B = {k: set(range(k * 64, k * 64 + 64)) for k in (2, 3)}
    I = set(range(172, 216))
    assert all(8 * 76 <= i < 8 * 85 for i in range(612, 676))
    assert I == {i - 8 * 55 for i in range(612, 656)}
    assert {i - 8 * 82 for i in range(656, 676)} < set(range(32))
    S = [set(range(64)) - {i % 64 for i in I & B[b]} for b in (2, 3)]
    assert len(S[0] & S[1]) == 20
    assert sorted([len(x) for x in S]) == [40, 44]
    penalties = (0, 2 * 20, 2 * 44)
    for n in range(89):
        for k in penalties:
            assert 512 * max(0, 144 - n - k) + 4 * n * 60 >= 13440
        assert 512 * (144 - n) >= 28672
    for r in range(60):
        assert 2 * r <= 128
        assert set(range(319 - r)) | set(range(128, 447 - r)) == set(range(447 - r))
    print("minimum ranks", 13440, 28672)


def final():
    d = 2558 + 511 + 2047 + 3 * 511 + 2 * 128
    assert d == 6905
    count = 32 * (256 + 511)
    scores = [
        4 * (16000 - d - 2048) - count,
        4 * (13440 - d) - count,
        8 * ((128 - 112) * 512 - d) - 32 * (128 + 64 + 2 * 59),
    ]
    assert min(scores) >= 376
    total = p(1290) + p(15355) + p(490) + 2**48 * p(min(scores))
    assert total < p(181)
    print("row 25", scores)


if __name__ == "__main__":
    layout()
    high()
    pre()
    overlap()
    final()
