from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, permutations

from all_openings import WEIGHTS, Q, estimate, flatness, segments


def matrix_test():
    rsum = flatness(WEIGHTS) * sum(WEIGHTS) ** 2
    for offset in range(8):
        rows = []
        for shift in range(128):
            row = [0] * 128
            for t, w in enumerate(WEIGHTS):
                j = offset + 8 * t - shift
                row[j % 128] = w if j >= 0 else -w
            rows.append(row)
        assert all(sum(map(abs, row)) == sum(WEIGHTS) for row in rows)
        cols = [{j: v for j, v in enumerate(col) if v} for col in zip(*rows)]
        for x in cols:
            assert (
                sum(abs(sum(v * y.get(i, 0) for i, v in x.items())) for y in cols)
                == rsum
            )
    print("exact absolute column sums of all eight Gram matrices", rsum)


def colex_test():
    for n in range(2, 10):
        for weight in range(1, n + 1):
            shell = sorted(combinations(range(n), weight), key=lambda x: x[::-1])
            for total in range(1, len(shell) + 1):
                parts = segments(n, weight, total)
                pos = 0
                for width, k, size in parts:
                    group = shell[pos : pos + size]
                    assert len({x[k:] for x in group}) == 1
                    assert {x[:k] for x in group} == set(combinations(range(width), k))
                    pos += size
                assert pos == total
    print("colex support segments checked through length nine")


def check_exp():
    with localcontext() as ctx:
        ctx.prec = 72
        a = Decimal(1344) / 10000
        t = Decimal(44) / 1000
        for b in (4, 8):
            h = ((t * b).exp() + (-t * b).exp()) / 2
            e = Decimal(0)
            for n, k, size in segments(128, 31, 2**98):
                p = min(a * 128 / n, Decimal(1))
                e += size * h ** (31 - k) * (1 + (h - 1) * p) ** k
            actual = 2 * (-t * 1365).exp() * (e / 2**98) ** 110
            bound = estimate(F(1344, 10000), b)
            actual_bound = Decimal(bound.numerator) / bound.denominator
            assert actual <= actual_bound <= actual + Decimal("1e-33")
            print(
                "colex independent decimal check",
                b,
                "value",
                str(actual)[:12],
                actual.adjusted(),
            )


def packing():
    native = [[0] * 128 for _ in range(128)]
    for k in range(16):
        native[k][4 * k] = 1
        native[64 + k][64 + 4 * k] = 1
        for j in range(1, 4):
            a = 4 * k + j
            b = 4 * k + 64 + 4 - j
            native[k + 16 * j][a] = 1
            native[k + 16 * j][b] = 1
            native[k + 64 + 16 * (4 - j)][a] = -1
            native[k + 64 + 16 * (4 - j)][b] = 1
    assert [sum(map(abs, row)) for row in native].count(1) == 32
    for k, row in enumerate(native):
        assert sum(map(abs, row)) in (1, 2)
        vis = [i for i, x in enumerate(row) if x]
        for r in range(4):
            for j in range(8):
                z = [
                    ((128 * r + i) // 256 * 256 * 8 + 128 * r % 256 + 256 * j + i)
                    for i in vis
                ]
                assert all(a % 128 == i for a, i in zip(z, vis))
                assert len({a // 128 for a in z}) == 1
        for t in range(16):
            assert all((128 * t + i) % 128 == i for i in vis)
    for c in range(-16, 17):
        projection = sum(c * 16**j for j in range(8)) % Q
        assert (projection == 0) == (c == 0)
    print(
        "packed index reconstruction checked at every coordinate, plane and component"
    )


def pooled():
    def price(a, b, x):
        return max(0, x - a) ** 2 + b * x

    for x0, x1, x2 in permutations(range(5), 3):

        def values(x, x0=x0, x1=x1, x2=x2):
            return price(x0, x1, x), price(x1, x2, x), price(x2, x0, x)

        prior = [values(x) for x in range(4)]
        for a in range(55):
            top = sum(max(0, sum(row) - a) for row in prior)
            for p in permutations(range(4)):
                for q in permutations(range(4)):
                    assert (
                        sum(
                            max(0, prior[x][0] + prior[p[x]][1] + prior[q[x]][2] - a)
                            for x in range(4)
                        )
                        <= top
                    )
    print("finite common scalar upper comparison checked on every tested permutation")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    matrix_test()
    colex_test()
    check_exp()
    packing()
    pooled()
