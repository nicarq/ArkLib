from fractions import Fraction

assert __debug__


def clean(allowed, n, r, b):
    cells = {j for j in allowed if not j % 2}

    def target(j):
        return (r - 2 * b) * n // 2 + j // 2

    selected = set()
    while cells:
        j = max(cells, key=lambda k: (all(target(i) != k for i in cells), -k))
        cells.discard(j)
        if target(j) == j:
            continue
        cells.discard(target(j))
        cells = {i for i in cells if target(i) != j}
        selected.add(j)
    assert selected.isdisjoint(map(target, selected))
    return sorted(selected)


def low(m, ring, scalar, bits, arity):
    k = m - ring
    saving = (bits - (42 if arity == 12 else 0)) * k
    assert k > 0 and saving - arity * scalar - 4096 - m >= 256, (m, k, scalar, saving)


def grille(m, ring, scalar, bits, groups=0):
    for factors in (1, 2):
        assert (
            bits * ((m - ring) * 64 * factors - scalar) - 42 * groups - 2048 * factors
            >= 256
        ), (m, ring, scalar, bits, factors)


def raw(positions, n, row, start, end, planes, ring, scalar):
    indices = {n * row + j - start for j in positions if 0 <= n * row + j - start < end}
    groups = {i // planes for i in indices}
    grille(
        sum(i % planes != planes - 1 for i in indices),
        ring,
        scalar,
        12 - planes,
        len(groups),
    )


def high(C):
    H = set(range(16, 256)) - C
    assert len(H) >= 208
    assert 80 - len(C) >= 48
    for b in range(6):
        count = sum(
            (512 * b + 256 + j) % 3 == 0 and j < 254 and j not in range(112, 120)
            for j in H
        )
        assert 320 * count - 11 * (255 + 128 + 5 * 128) - 4096 > 256
    grille(len(H), 11, 255, 4)
    for r in range(4):
        J = clean(H, 256, r, 1)
        low(len(J), 12 + r, 255, 512, 10)
    for r in [4, 5, 6]:
        raw(H, 256, r, 1108, 672, 7, 12 + r, 255)
    grille(len(H & set(range(180))), 19, 255, 1)


def near():
    grille(88, 1, 255, 1)
    A = set(range(128, 256))
    for r in range(4):
        J = clean(A - set(range(133, 140)), 256, r, 0)
        low(len(J), 3 + r, 255, 512, 10)
    for r in [4, 5, 6]:
        raw(A, 256, r, 1108, 672, 7, 3 + r, 255)
    grille(52, 10, 255, 1)


def last():
    high(set())
    for b in range(4):
        interval = range(64 if b == 0 else 0, 128)
        order = [1, 0, 2, 3] if b == 0 else ([2, 3, 0, 1] if b % 2 else [0, 1, 2, 3])
        for i, r in enumerate(order):
            J = clean(interval, 128, r, b % 2)
            C = {64 * r + j // 2 for j in J}
            assert len(C) == len(J)
            for c in C:
                assert any(
                    0 <= 256 * s + c - 1108 < 672 and (256 * s + c - 1108) % 7 != 6
                    for s in (4, 5, 6)
                )
            if not b:
                high(C)
                if r <= 1:
                    assert max(C) < 128
                    low(len(J), 1 + i, 2, 640, 12)
                else:
                    low(len(J), 12 + i, 255, 640, 12)
            else:
                low(len(J), 23 + i, 510, 640, 12)
        for r in [4, 5, 6]:
            raw(
                interval,
                128,
                r,
                560,
                336,
                6,
                (12 if not b else 23) + r,
                255 if not b else 510,
            )


def cost():
    u = lambda k: Fraction(1, 2**k)
    assert u(256) + 127 * u(206) < u(198)
    assert Fraction(5, 4) ** 128 < 2**42
    price = 2 * (u(160) + 5 * u(198) + u(182) + 10**6 * 4096 * u(256))
    assert price < u(158)
    print(float(price))


if __name__ == "__main__":
    near()
    last()
    cost()
