from fractions import Fraction as Q
from itertools import pairwise, product

from spacedtriple import check_positions, grid, shift

assert __debug__

C = 256
P = 2**32 - 99
D = 8 * C
ETA = Q(2**32, P)


def boundary(side, reverse, inactive):
    def slot(j):
        return 10 - j if reverse else j

    target = (0, 2)[side] + int(inactive)
    group = 2 if side else int(inactive)
    if reverse:
        group = 7 - group
    price = 0
    costs = [0] * 16
    slots = [(1, 0), (1, 1), (0, 0), (1, 2)]
    if inactive:
        slots.extend([(0, 1), (1, 3)])
    for r, j in slots:
        start = 8 * slot(j)
        for x in range(start, start + 8):
            if (r, j) == (side, target):
                if x // 11 == group:
                    price += 3 - int(x % 11 == 10)
            else:
                index = (1 - 2 * side) * (x // 11 - group) % 8
                costs[index + 8 * int(r != side)] += 3
    return price, costs


def crossing(reverse, inactive=False):
    p, v = boundary(0, reverse, inactive)
    h, w = boundary(1, reverse, inactive)
    loss = h * v[0] + p * w[0]
    loss += sum(min(h * x, p * y) for x, y in zip(v[1:], w[1:]))
    return Q(p * h - loss, p + h)


def rank_chain(seed, direction, tests, dimension=16):
    current = initial = grid(seed)
    assert len(initial) == dimension - 1 and all(seed)
    bound = Q()
    for columns, t, i, y, d in tests:
        assert str(t) in columns
        new = i, (y + d) % 8
        assert new not in current
        p = cost = 0
        for r, j in product(range(3), map(int, columns)):
            start = 8 * (2 * r + j)
            for x in range(start, start + 8):
                if (r, j) == (i, t):
                    if x // 11 == y:
                        p += 3 - int(x % 11 == 10)
                elif (r, (x // 11 + d) % 8) not in current:
                    cost += 3
        assert p > 0
        bound += Q(C * cost + 200, p)
        current = current | {new}
    assert shift(initial, direction) <= current
    assert bound < C
    return bound


def rank_two():
    seed = "01234", "12345", "23456"
    right = [("012345", 5, 2, 7, 0), ("012346", 6, 1, 6, 0), ("012346", 6, 0, 5, 0)]
    assert rank_chain(seed, 1, right) == Q(428, 3)
    for m in range(3, 7):
        w = "0123456".replace(str(m), "")
        left = [("123456", 1, 0, 0, 7), (w, 0, 1, 1, 7), (w, 0, 2, 2, 7)]
        assert rank_chain(seed, -1, left) == Q(3093, 17)
    left = [("01234", 4, 2, 6, 0), ("01234", 4, 1, 5, 0), ("01234", 4, 0, 3, 1)]
    right = [("23456", 2, 0, 1, 6), ("23456", 2, 1, 2, 6), ("23456", 2, 2, 4, 5)]
    assert rank_chain(("0123", "1234", "0123457"), 1, left) == Q(10492, 63)
    assert rank_chain(("0123456", "1234", "2345"), -1, right) == Q(17454, 85)


def geometry():
    count = 0
    for t in range(65, 93):
        starts = [256 * (t + 8 * i) - 16768 for i in range(3)]
        if t == 65:
            for k, h in product(range(11), range(6)):
                col = 5 + 11 * k + h
                assert 3 <= col <= 252 and starts[0] + col < 0
                assert divmod(starts[1] + col, 11) == (175 + k, h)
                assert divmod(starts[2] + col, 11) == (361 + k, h + 2)
        for row, j in product(range(3), range(256)):
            raw = starts[row] + j
            assert raw < 11 * 1024
        for j in range(250):
            if starts[0] + j < 0 or (starts[0] + j) % 11:
                continue
            count += 1
            if j + 17 < 256:
                assert 3 <= j + 7 and j + 10 <= 252
                for k in range(4):
                    assert (starts[2] + j + 7 + k) % 11 == k
                    assert (starts[0] + j + 10 - k) % 11 == 10 - k
                    if k >= 2:
                        assert (starts[1] + j + 7 + k) % 11 == k - 2
                        assert (starts[1] + j + 10 - k) % 11 == 12 - k
            assert all((a + j) % 11 == 2 * i for i, a in enumerate(starts))
            assert j <= 252 and j + 6 >= 3
            for step, indices in [
                (1, list(range(j + 7, 256))),
                (-1, list(range(j - 1, -1, -1))),
            ]:
                entries = []
                for k, col in enumerate(indices):
                    for r, a in enumerate(starts):
                        if a + col >= 0 and (a + col) % 11 == (0 if step == 1 else 10):
                            entries.append((k, r))
                for (k, r), (l, s) in pairwise(entries):
                    assert l - k >= 2
                    if l - k == 2:
                        assert r != s
                for k, r in entries:
                    if len(indices) - k >= 4:
                        col = indices[k]
                        assert all(
                            (starts[r] + col + step * v) % 11
                            == (v if step == 1 else 10 - v)
                            for v in range(3)
                        )
    return count


def prices():
    assert ETA**D < 2
    assert ETA ** (9 * C + D) < Q(1001, 1000)
    assert crossing(False, True) == Q(15, 13)
    assert crossing(True, True) == Q(21, 19)
    assert crossing(False) == Q(18, 5)
    assert crossing(True) == Q(85, 28)
    assert min(crossing(i) for i in (True, False)) * C > 770
    assert Q(5, 4) ** D * ETA**D * Q(1, 8 ** (7 * C)) < Q(1, 2**4700)
    packet = Q(1, 2**4700)
    pair_test = 642 * Q(1, 2**255) + 6 * Q(1, 2**5300)
    triple = (
        264 * Q(1, 2**187) + 4 * pair_test + 8 * packet + Q(1, 2**199) + Q(1, 2**769)
    )
    pair = 2 * (256 * Q(1, 2**187) + pair_test + 2 * Q(1, 2**16382))
    assert triple < Q(1, 2**178) and pair < Q(1, 2**177)
    cases = check_positions()
    assert cases == 96
    assert cases * (4 * triple + 6 * pair) < Q(1, 2**168)
    assert 66 * cases * (4 * triple + 6 * pair) < Q(1, 2**162)
    extended = cases * (4 * (triple + Q(1, 2**174)) + 6 * pair)
    assert extended < Q(1, 2**165) and 66 * extended < Q(1, 2**159)


if __name__ == "__main__":
    rank_two()
    prices()
    print(geometry(), "overlaps, original bound 2^-162, fixed-line corollary 2^-159")
