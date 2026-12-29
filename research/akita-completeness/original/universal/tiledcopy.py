from fractions import Fraction as Q

from sixcolumns import price

assert __debug__

P = 2**32 - 99
C = 256
D = 8 * C
ETA = Q(2**32, P)


def slot(i, j):
    return range(8 * (2 * i + j), 8 * (2 * i + j + 1))


def chunks(i, groups):
    return {(x // 11, x % 11) for j in groups for x in slot(i, j)}


def geometry():
    assert all(x // 11 <= 2 for j in range(4) for x in slot(0, j))
    assert [(x // 11, x % 11) for j in range(4) for x in slot(2, j) if x // 11 < 3] == [
        (2, 10)
    ]
    assert {(g, d) for g, d in chunks(1, range(4)) if g == 1} == {
        (1, d) for d in range(5, 11)
    }
    assert all((g, d) in chunks(1, range(4)) for g in (2, 3) for d in range(11))
    assert chunks(1, [3]) == {(3, d) for d in range(7, 11)} | {(4, d) for d in range(4)}
    assert chunks(2, [3]) == {(5, d) for d in range(1, 9)}
    assert {(g, d) for g, d in chunks(2, range(3)) if g == 5} == {(5, 0)}
    assert all(
        sum(x % 11 != 10 for x in slot(i, j)) >= 7 for i in (1, 2) for j in range(4)
    )


def reflection():
    first = {(0, i) for i in (1, 2, 3)} | {(1, i) for i in (2, 3, 4, 5)}
    second = {(0, i) for i in (1, 2, 3)} | {(1, i) for i in (2, 3, 4)}
    mirrored = {(1 - r, (4 + 5 - i) % 8) for r, i in second}
    assert mirrored.isdisjoint(first | {(0, 4)})
    assert (0, 4) not in first and (1, 5) not in second
    assert Q(12 * (27 + 5 - 16), 27) - 5 == Q(19, 9)


def prices():
    for support in [(2, 3), (2, 4), (3, 4), (2, 3, 4)]:
        assert price(2, support, support) >= 2
    ratio = Q(P + 5 * ((P - 1) // 8), P)
    assert ratio <= Q(13, 8)
    assert ETA**D < 2
    counted = Q(5, 4) ** D * ETA**D * Q(2 ** (34 * C), 8 ** (14 * C))
    shifted = ETA**D * Q(1, 2 ** (19 * C // 9))
    ties = ETA**D * Q(1, 2 ** (117 * C // 4 - (3 + 24) * C))
    assert (ties + 12 * counted + shifted) * ratio**C < Q(1, 2**358)
    first = {(0, i) for i in (0, 1)} | {(1, i) for i in (1, 2, 3)}
    second = {(0, i) for i in (0, 1)} | {(1, i) for i in (1, 2)}
    assert {(1 - r, (5 - i) % 8) for r, i in second}.isdisjoint(first | {(0, 2)})
    assert Q(6 * 21 - 6 * (6 + 8), 6 + 21) == Q(14, 9)
    assert price(2, (0, 1), (0, 1)) == Q(15, 13)
    assert Q(21, 32) * (27 - 12) > 9
    ties3 = ETA**D * Q(1, 2 ** ((9 - 7) * C))
    shifted3 = ETA**C * Q(1, 2 ** (14 * C // 9))
    assert (ties3 + 6 * counted + shifted3) * Q(133, 128) ** C < Q(1, 2**380)


if __name__ == "__main__":
    geometry()
    reflection()
    prices()
    print("copy comparison below 2^-179 before ordinary pivot exclusions")
