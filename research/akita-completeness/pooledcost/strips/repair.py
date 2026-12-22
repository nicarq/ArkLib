from fractions import Fraction as F
from math import comb

Q = 2**32 - 99
SELECT = F(251, 250)


def windows():
    parts = [
        ("fixed", 256 * 11),
        ("A", 2048 * 11),
        ("B", 8 * 256 * 11),
        ("D", 256 * 11),
        ("B", 8 * 256 * 32),
        ("D", 256 * 32),
        ("chain", 2 * 128 * 11),
        ("chain", 2 * 128 * 32),
        ("chain", 2 * 64 * 11),
    ]
    suffix = [kind for kind, n in parts for _ in range(n)]
    assert len(suffix) == 57546368 - 28032 * 2048
    for b, required in enumerate(
        [{"A", "B"}, {"B", "D"}, {"B", "D", "chain"}, {"chain"}], 6
    ):
        cols = {s // 3 for s in range(64 * b, 64 * b + 64)}
        reads = {tag for j, tag in enumerate(suffix) if 128 + j // 2048 in cols}
        assert reads - {"fixed"} == required
        anchors = {}
        for i in range(1024):
            rows = {}
            for v in range(16768 + 11 * i, 16768 + 11 * i + 11):
                r, j = divmod(v, 256)
                if r < 109 and 32 <= 3 * j - 64 * b <= 62:
                    rows[r] = rows.get(r, 0) + 1
            if max(rows.values(), default=0) >= 8:
                anchors[i] = rows
        assert len(anchors) == [24, 28, 24, 24][b - 6] and 2 * len(anchors) > 47
        print(
            "block, suffix reads, available anchors", b, sorted(required), len(anchors)
        )
    d = 2558
    size = Q**128 * 16**d + 2 * Q**64 * 256**d
    assert size**2 * 8 ** (256 * (88 - 8 * 8)) * 2**2050 < Q**2048
    print("distinct mask pair below 2^-2050")


def geometric(bits, loss):
    step = F(1, 2 ** (bits - 512))
    return 4 * 2**loss * step / (1 - step)


def hankel():
    assert 2 * 1024 * 2048 * 99 < Q
    assert F(Q, Q - 1) ** 8 < 2
    assert max(2048 + 21 * d for d in range(3)) == 2090
    cases = [
        ("6", 64, 2090, 2047, 598, 175),
        ("7 to 9", 96, 2090, 511, 534, 2700),
        ("15 or 29", 320, 2090, 0, 86, 173),
        ("15 opening", 96, 1900, 2558, 724, 161),
    ]
    for name, kept, limit, d, free, bits in cases:
        s = 2 * (1408 - kept) - limit
        assert s == free
        p = geometric(8 * s, 2 * d)
        assert p < F(1, 2**bits)
        print("case, free, minimum rank, saving in bits", name, s, 4 * s - d, bits)
    early = set(range(213))
    target = [set(range(64 * a, 64 * a + 64)) | set(range(32)) for a in range(10)]
    s = 2 * (min(len(early - h) for h in target) - 11 * 2)
    tops = sum((8 * j + t) % 11 == 10 for j in early for t in range(8))
    assert s == 190 and tops <= 20 * 8
    assert geometric(12 * s - 160, 3 * 511) < F(1, 2**72)
    print("15 early zeros, free, top chunks, saving in bits", s, tops, 72)


def opening():
    ids = [
        i
        for i in range(1024)
        if all(
            98 <= v // 256 <= 108 and v // 256 == (16768 + 11 * i) // 256
            for v in range(16768 + 11 * i, 16768 + 11 * i + 11)
        )
    ]
    assert len(ids) == 246
    k = 296
    m = k * 7
    c = sum(
        (-1) ** j * comb(2 * k, j) * comb(2 * k - 1 + m - 8 * j, 2 * k - 1)
        for j in range(m // 8 + 1)
    )
    bad = F(8, Q**4) * (1 + 250 * 7 * (14 * k + 1) * F(8 ** (2 * k), c) ** 6)
    assert bad < F(1, 2**59)
    bits = 45 * ((len(ids) - 47) * 2048) // (2 * k) - 8 * 11 * 16
    size = Q**128 * 16**2813 + 2 * Q**64 * 256**2813
    assert size < 2**24554
    assert 10 * size * 2**1588 < 2**bits
    print("15 available labels, atom saving, point saving", len(ids), bits, 59)
    return bad


def example():
    unit = set(range(384, 1408))
    support = set(range(256, 320)) | unit
    for a in range(10):
        protect = set(range(256)) | set(range(64 * a, 64 * a + 64))
        missing = {j - 384 for j in unit & protect}
        assert all(i < 256 and 256 + i % 64 not in protect for i in missing)
        assert len(missing) == len({i % 64 for i in missing})
    assert max(support) < 1408
    assert all((i + 384) // 5 != (256 + i % 64) // 5 for i in range(256))
    print("ten deletions checked, full ranks, zero tail")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    windows()
    hankel()
    bad = opening()
    example()
    terms = [
        (240, 19450),
        (60, 161),
        (10, 72),
        (40, 129),
        (40, 130),
        (1, 128),
        (1, 2050),
        (1, 1588),
        (1, 4596),
        (1, 14290),
        (1, 347),
        (10, 256),
    ]
    total = SELECT * (bad + sum(F(n, 2**b) for n, b in terms))
    assert total < F(1, 2**59)
    assert SELECT * F(2**32, Q) ** 128 < F(201, 200)
    print("selected loss below 2^-59, image density below 201/200")


if __name__ == "__main__":
    main()
