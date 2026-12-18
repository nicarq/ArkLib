"""Supporting lines for the joint L3 and L4 diagnostic, using exact rational powers."""
from fractions import Fraction as F
from math import ceil
from prices import ATTEMPTS as N, LIMIT, high_region, price

ETA = F(646, 10**6)


def coefficients(pivot):
    assert 0 <= pivot < 1
    b = N / (1 + (N-1)*pivot)
    a = b / (N * (1-pivot)**(N-1))
    assert a >= 1 and 1 <= b <= N
    assert a * (1-pivot)**N + b*pivot == 1
    assert N * a * (1-pivot)**(N-1) == b
    return a, b


def table(u_ppm, scale, excess_ppm):
    pivot = F(scale, 1000*N)
    a, b = coefficients(pivot)
    target = (F(1, 100)-ETA)/(1-ETA)
    base = F(u_ppm+excess_ppm, 10**6)
    available = (target-a*base)/b
    ppb = int(10**9*available)
    assert ppb > 0
    loss = ETA + (1-ETA)*(a*base+b*F(ppb, 10**9))
    assert loss <= F(1, 100) < loss+(1-ETA)*b/10**9
    return u_ppm, excess_ppm, scale, ceil(a*10**6), ceil(b*1000), ppb, ceil(10**9*loss)


def extremal_check():
    for index in range(1, 40):
        pivot = F(index, 100)
        n = 7
        b = n / (1+(n-1)*pivot)
        a = b / (n * (1-pivot)**(n-1))
        for trial in range(41):
            p = F(trial, 40)
            q = 1-p
            g = sum(q**i for i in range(n))
            assert g*p + q**n == 1
            for x in [0, p/3, p]:
                direct = sum(q**i*x for i in range(n)) + q**n
                assert direct <= a*q**n + b*x
        assert a * (1-pivot)**n + b*pivot == 1
    print("7 attempts, 39 tangents, 41 admission rates, 3 joint adverse rates each")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    assert price(LIMIT)['exhaustion_upper_ppb'] <= ETA*10**9
    assert high_region()['exhaustion_upper_ppb'] <= ETA*10**9
    extremal_check()
    print("L3_ppm extra_ppm pivot_thousandths_over_N a_up_1e6 b_up_1e3 raw_ppb total_up_ppb")
    for u, k, add in [(5112, 605, 0), (5112, 427, 1000), (6058, 435, 0), (6514, 362, 0)]:
        print(*table(u, k, add))
