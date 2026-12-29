from math import comb

from rich import bound

from middle import geometry, words

assert __debug__


def energy():
    total = 0
    for d in range(32):
        for s in range(32 - d):
            b = 2 * (31 - d - s)
            n = comb(128, d) * 2**d * comb(128 - d, b) * 2**b
            count = comb(b, b // 2) * comb(128 - d - b, s) * 2**s
            total += n * count**2
    assert total * 2 ** (304 - 129) < 2 ** (4 * 129)


def masks():
    assert sum(comb(64, j) * 2**j for j in range(32)) < 2**93
    assert 258 - 93 == 165
    assert 256 * 23 - 1 - 1536 * 3 - 2 * 128 * 3 - 4 >= 500
    assert 9 * 46 - 1 - 3 >= 400
    assert pow(2**32 - 99, 8, 32) == 1 and pow(2**32 - 99, 4, 32) != 1


def first():
    for r in [0, 1, 2, 3, 4, 5, 10, 11]:
        m = geometry(r)
        zero = sum(n * sum(words(t) for l, t in p if not l) for p, n in m.items())
        top = max(sum(words(t) for l, t in p if l) for p in m)
        assert bound(zero + top, 1) + 170 < 5887
        if r in (1, 4, 10):
            continue
        assert zero == 1024 and top <= 4352
        assert bound(zero + 2 * top, 1) + 170 < 65535
        assert bound(zero + 3 * top, 1) + 171 < 9000


def minor():
    assert 6 * 511 < 3 * 1024
    assert 4 * 511 < 2 * 1024
    assert 3 * 511 + 2 * 255 < 2 * 1024


if __name__ == "__main__":
    masks()
    first()
    energy()
    minor()
    print("one to three contributing rows")
