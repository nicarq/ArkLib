from analytic import C, R, mid
from fractions import Fraction as Q
from math import comb
from angles import exp_minus

assert __debug__


def input_data():
    assert 2**98 - comb(126, 31) <= Q(12, 100) * 2**98
    assert Q(12, 100) / Q(246, 1000) <= Q(49, 100)
    assert all(exp_minus(77 * k * k, 246000)[1] <= C[k] - 1 for k in range(1, 17))
    print(R, *exp_minus(100, 10**6))
    print(*C)
    for t in range(0, 17, 4):
        v = [max(0, 2 * mid(x) ** 2 - t) for x in range(256)]
        assert sum(a * (-1) ** x for x, a in enumerate(v)) == 0
        assert 254 * sum(x * x for x in v) < 1000**2 * 256
        f0 = Q(sum(v) * R, 256)
        assert f0.denominator == 1
        print(int(f0))
        for k in range(1, 128):
            a = sum(u * C[(k * x) % 256] for x, u in enumerate(v))
            if k == 1:
                assert a < 0
                f = -((-a - sum(v)) // 128)
            elif k <= 4 and a + sum(v) < 0:
                f = 0
            else:
                f = (abs(a) + sum(v) + 127) // 128
            print(f)


if __name__ == "__main__":
    input_data()
