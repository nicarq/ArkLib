"""Exact integers behind the pool statements of Filter.lean (Section 5). Run anywhere."""
from math import comb, log2
from fractions import Fraction as F

N = 2**130
shell = comb(128, 31) * 2**31
m0 = -(-12 * shell // 25)
print("shell", shell, "m0", m0, "12*shell % 25 =", 12 * shell % 25)


def fail(b, k):
    return sum(comb(b, j) * m0**j * (N - m0)**(b - j) for j in range(k))


for b, k in [(172, 8), (165, 7), (151, 5)]:
    f = fail(b, k)
    assert f * 2**79 <= N**b
    print(b, k, "log2 P[run out] <=", log2(F(f, N**b)))
