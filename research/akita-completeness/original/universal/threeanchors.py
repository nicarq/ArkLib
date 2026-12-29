from fractions import Fraction

assert __debug__

CASES = {
    2: [(1, 1, 1, 2), (2, 2, 2, 3), (3, 2, 3, 4), (4, 3, 4, 5)],
    1: [(2, 1, 2, 2), (1, 0, 1, 1), (0, 0, 0, 0), (4, 3, 4, 4)],
    3: [(1, 1, 1, 3), (2, 2, 2, 4), (3, 2, 3, 5), (4, 3, 5, 6)],
}


def digits(d, side, column):
    start = 8 * (column + side * d)
    return range(start, start + 8)


def test(d, m, side, t, r):
    order = [3, 2, 1, 0] if d == 1 else [0, 1, 2, 3]
    assert t == order[m] if m < 4 else 4 <= t < 11 - d
    pivots = [(h, s) for h in [0, 1] for s in order[:m]]
    costs = [0] * 16
    for h, s in pivots + [(1 - side, t)]:
        for chunk in digits(d, h, s):
            index = (1 - 2 * side) * (chunk // 11 - r) % 8 + (h ^ side) * 8
            costs[index] += 3
    p = sum(
        3 - int(chunk % 11 == 10) for chunk in digits(d, side, t) if chunk // 11 == r
    )
    assert p > 0
    return p, costs


def check():
    for d, rows in CASES.items():
        assert len(rows) == 4
        for m, (t, r, u, s) in enumerate(rows, 1):
            p, v = test(d, m, 0, t, r)
            h, w = test(d, m, 1, u, s)
            loss = (
                h * v[0] + p * w[0] + sum(min(h * v[k], p * w[k]) for k in range(1, 16))
            )
            value = Fraction(p * h - loss, p + h)
            assert value >= 1
            print("offset", d, "pivots", m, "price", value)
    q = 2**32 - 99
    D = 2048
    assert 8 ** (4 * D) * 2**8191 < q**1024
    failure = 256 * Fraction(1, 2**187) + Fraction(1, 2**8191)
    failure += Fraction(1, 2**4700) + Fraction(1, 2**255)
    assert 946 * (2 * failure + 4 * Fraction(1, 2**16382)) < Fraction(1, 2**168)
    print("common exception < 2^-168")


if __name__ == "__main__":
    check()
