from fractions import Fraction as F

from suffix import q, window

assert __debug__


def loss(e):
    return F(1, 2 ** min(e, 20000))


def root():
    assert 11264 * 256 == 1408 * 2048
    assert 11 * 128 == 1408
    assert 768 - 15 * 11 - 219 == 384
    assert 768 - 384 == 384
    d = 511 + 2047
    total = F()
    for r in range(1, 257):
        dual = 9 * r if r < 256 else 8 * 511
        bits = 2 * (384 * 8 * r - d) - 32 * dual
        assert bits >= 740
        total += 4 * loss(bits)
    assert total < loss(737)
    assert q == 2**32 - 99 and 2 * 1024 * 2048 * 99 < 2**32
    print("root correction < 2^-737")


def raw():
    for t in [65] + list(range(71, 77)) + list(range(78, 96)) + list(range(98, 109)):
        n = len(window(t)) - (161 - 141 if t == 65 else 22)
        earlier = 65 if t == 65 else 109
        assert n - earlier >= 26
    assert 2 * (26 * 1024 - 2044) - 32 * 1024 > 16000
    assert sum(
        8 * loss(4 * (72 * r - (1533 * r // 256 if r < 128 else 1533)) - 64 * r)
        for r in range(1, 257)
    ) < loss(200)
    assert (43 - 6) * 2 == 74
    assert (13 - 4) * 2 == 18
    margin = 4 * ((18 - 14) * 1024 - 511 - 636 - 3 * 128) - 4096
    assert margin == 6164
    assert 30 - 6 >= 24
    assert (112 * 3 - 32) * 24 - 128 * 11 - 2 > 5800
    print("D1 < 2^-200 on the opening grid, row 15 surplus", margin)


def groups(module):
    for k in range(7):
        low = module.lows(k)
        fixed, late = module.ysets(k)
        occupied = module.union(module.columns(r) for r in low if r < 12)
        d = (
            511
            + 636
            + 128 * sum(len(module.bands(k, b) & set(range(23))) for b in range(4))
        )
        fee = (65536 if 6 in low or 15 in low else 0) + 16384 * int(
            bool(low & {14, 15})
        )
        for j, t in enumerate(sorted(late)):
            clean = set(range(2, 254)) - occupied
            if t == 65:
                clean &= set(range(161, 254))
            n = len(clean) - (22 if 71 <= t <= 95 and t != 77 or t >= 98 else 0)
            for s in [1, 2]:
                bits = 2 * ((n - len(fixed) - j) * 1024 * s - d) - 32768 * s - fee
                assert bits > 20000, (k, t, s, bits)
        for b in range(4, 10):
            rows = module.bands(k, b)
            used = module.union(module.touched(t) for t in rows if t >= 23)
            if 14 in rows:
                choices = set(range(96, 109)) - used
                assert choices & {96, 97} or len(choices) > 4
            else:
                assert len(set(range(66, 109)) - used) > 6
    print(module.__name__, "low Y surplus > 20000, high response donor exists")


def budget():
    p = loss
    assert 2 * (
        p(182)
        + 2 * p(178)
        + 2 * p(200)
        + p(235)
        + p(185)
        + 2 * p(228)
        + p(29995)
        + p(4000)
    ) < p(175)
    total = p(737) + p(5800) + p(15500) + p(182) + 20 * p(178) + 2**33 * p(1000)
    assert total + F(101, 100) * p(175) < p(173)
    print("joint rank and comparison exception < 2^-173")


if __name__ == "__main__":
    import together

    root()
    raw()
    groups(together)
    budget()
