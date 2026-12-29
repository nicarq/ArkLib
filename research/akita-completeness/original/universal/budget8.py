from fractions import Fraction as Q


def bit(x):
    return Q(1, 2**x)


rates = (146, 139, 132, 124, 113, 94, 80, 70, 60, 50, 42, 29, 25)
grades = (12, 26, 35, 45, 55, 70, 80, 90, 100, 110, 120, 140, 150)


def budget():
    previous = 0
    main = Q(0)
    for b, r in zip(grades, rates, strict=True):
        main += min(1, 15 * bit(previous)) * bit(r)
        previous = b
    main += 15 * bit(150)
    main += bit(152) + 15 * bit(150)
    paired = Q(221, 1000) * bit(136)
    rank = 2 * bit(171) + 4 * bit(173) + 2 * bit(175) + 8 * bit(155)
    extras = bit(149) + bit(160) + 4 * bit(147) + bit(145) + bit(142) + 1536 * bit(160)
    prior = (
        4 * (bit(157) + bit(160) + 64 * bit(151) + 512 * bit(162)) + Q(39, 40) ** 4096
    )
    total = 4 * main + paired + rank + Q(11, 10) * extras + prior
    print(float(main * 2**136), float(total * 2**136))
    assert total < bit(137)


if __name__ == "__main__":
    budget()
