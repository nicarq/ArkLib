from collections import defaultdict
from fractions import Fraction as F
from math import comb


def singletons():
    choices = [comb(16, i) * 2**i for i in range(17)]
    states = {(0, F(1)): 1}
    pairs = defaultdict(int)
    for i, p in enumerate(choices):
        for j, q in enumerate(choices):
            pairs[(i + j, min(1, F(1, p) + F(1, q)))] += p * q
    for _ in range(4):
        nxt = defaultdict(int)
        for (s, x), m in states.items():
            for (t, y), n in pairs.items():
                if s + t <= 31:
                    nxt[s + t, min(x, y)] += m * n
        states = nxt
    assert sum(v for (s, y), v in states.items() if s == 31) == comb(128, 31) * 2**31
    total = sum(v * y for (s, y), v in states.items() if s == 31)
    assert total.denominator == 1
    return total / 2**129


if __name__ == "__main__":
    p = singletons()
    print("singleton upper fraction", p)
    assert p + 4 * 3**32 * F(1, 2**450) < F(913, 10**7)
    print("all one-component tests < 913/10^7")
