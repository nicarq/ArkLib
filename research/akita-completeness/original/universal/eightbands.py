from collections import Counter
from fractions import Fraction as Q

assert __debug__
q = 2**32 - 99
rows = (0, 1, 2, 3, 4, 5, 10, 11)


def price(radix):
    counts = [1]
    for _ in range(44):
        counts = [
            sum(counts[max(0, i + 1 - radix) : i + 1])
            for i in range(len(counts) + radix - 1)
        ]
    mass = radix**44
    assert sum(counts) == mass
    exact = Q(16 * max(counts), mass)
    modular = Q(16 * max(sum(counts[i::16]) for i in range(16)), mass)
    if radix == 8:
        assert exact**4 * 32 <= 1
        assert modular <= 1 + Q(1, 10**8)
    else:
        assert exact**100 * 2**21 <= 1
        assert modular**25 <= 2
    print(radix, float(exact), float(modular))


def geometry(r):
    c = sorted({j // 3 for j in range(64 * r, 64 * (r + 1))})
    f = [j for j in c if all((3 * j + i) // 64 == r for i in range(3))]
    low = [j for j in c if 3 * j // 64 == r]
    assert len(c) == 22 and len(low) in (21, 22) and len(f) in (20, 21)
    assert set(f) <= set(low)
    assert c[-1] < 128 or c[0] >= 195
    selected = range(66, 110) if c[-1] < 128 else range(65, 109)
    words = {}
    digits = Counter()
    for t in range(110):
        for j in c:
            a = 256 * t + j - 16768
            assert (t in selected) == (0 <= a < 11264)
            if t not in selected:
                continue
            for k in range(8):
                g, d = divmod(8 * a + k, 11)
                assert words.setdefault(g, t) == t
                if j in low:
                    digits[d] += 256
    gaps = sum(8 * (g // 8) + (g + 1) % 8 not in words for g in words)
    assert len(words) == 744 and 256 * len(words) == 190464 and gaps == 72
    n = 2048 * len(low)
    assert digits == Counter(dict.fromkeys(range(11), 4 * n))
    middle_and_high = [j for j in c if j not in low and (3 * j + 1) // 64 == r]
    observed = 2048 * (len(f) + len(low) + len(middle_and_high))
    n_all = 2048 * (len(low) + len(middle_and_high))
    return n_all, observed


def surplus(n, observed, deficit, bands, sign, debit):
    enlarged = min(195072 - deficit, (190464 - deficit) * 5 // 4)
    drop = enlarged // (11 - bands)
    factor = 2 if sign else 1
    k = observed // factor - drop // factor
    return (
        Q(5, 4) * k - Q(104 * n, 1100) - debit * deficit - 2 - (2049 if sign else 4096)
    )


def guaranteed(n, observed, deficit, bands, debit):
    return min(surplus(n, observed, deficit, bands, s, debit) for s in (False, True))


def allowance(n, observed, bands, debit):
    return next(
        (
            d - 1
            for d in range(190465)
            if guaranteed(n, observed, d, bands, debit) < 180
        ),
        190464,
    )


def check():
    price(8)
    price(4)
    assert 99 * 190464 < 2**31 and 22 * 2048 < 10**8 // 2
    assert 64 * 72 + 190464 == 195072
    assert 44 * 7 < q
    assert 2 * 8 * 8 < 2**8
    for r in rows:
        n, h = geometry(r)
        a = allowance(n, h, 8, 32)
        b = allowance(n, h, 8, Q(21, 8))
        assert (a, b) == ((248, 3273), (208, 2743), (214, 2823))[r % 3]
        print(r, n, h, a, b)


if __name__ == "__main__":
    check()
