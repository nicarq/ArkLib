from fractions import Fraction as F
from functools import cache
from math import comb

from certificate import CYL, MASS

M = comb(126, 31)


@cache
def hyper(k):
    return [comb(k, i) * comb(126 - k, 31 - i) for i in range(32)]


def cases():
    for low in range(124):
        for mid in range(4):
            for high in range(2):
                m = low + mid + high
                if m in (0, 127):
                    continue
                a = set(range(low)) | set(range(123, 123 + mid))
                if high:
                    a.add(126)
                counts = [0] * 32
                for n, k, f, c in CYL:
                    u = sum(i < n for i in a)
                    s = len(a.intersection(f))
                    for i in range(max(0, u + k - n), min(k, u) + 1):
                        counts[s + i] += comb(u, i) * comb(n - u, k - i)
                assert sum(counts) == MASS
                yield low, mid, high, m, counts


if __name__ == "__main__":
    for q in (0, 1):
        peak = 0
        for low, mid, high, m, c in cases():
            t = q * (mid + 5 * high)
            diff = [
                10 * M * a - MASS * ((10 - t) * b + t * d)
                for a, b, d in zip(c, hyper(m), hyper(m - 1))
            ]
            acc = s = 0
            for j, z in reversed(list(enumerate(diff))):
                acc += z
                s += acc
                if s > peak:
                    peak = s
                    case = (low, mid, high, j)
        print(q, float(F(peak, 10 * M * MASS)), case if peak else None)
