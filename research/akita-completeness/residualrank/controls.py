from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import factorial, prod

from cubes import Q, one_digit


def cube_counts():
    for order in (3, 4, 5, 6):
        total = 0
        for steps in combinations_with_replacement(range(16), order-1):
            values = list(range(16))
            for step in steps:
                values = [values[i]-values[(i+step) % 16] for i in range(16)]
            weight = factorial(order-1) // prod(factorial(k) for k in Counter(steps).values())
            total += weight*sum(t**2 for t in Counter(values).values())
        assert Fraction(total, 16**(order+1)) == one_digit(order)
        print("order", order, "independent difference histogram", total)


def grid():
    for order in (3, 4, 5, 6):
        for depth in range(1, 5):
            radix = 16**depth
            mesh = Q*16**(4-depth)
            lower, upper = (order+1)*mesh*radix, 99*mesh*radix
            count = lower//Q+upper//Q+2
            assert Fraction(count, mesh) <= Fraction((100+order)*radix+2, Q)
            assert (100+order)*radix < Q
    for q in (61, 59):
        size = 64
        for x, step in product(range(q), range(4)):
            actual = (x+size-q) % size
            for frac in range(4*step+1):
                ideal = (4*x+frac) % (4*q)
                for radix in (2, 4, 8, 16):
                    if actual*radix//size == ideal*radix//(4*q):
                        continue
                    v = (ideal*radix) % (4*q)
                    assert v <= 4*step*radix or 4*q-v <= 4*(size-q)*radix
    print("coupling boundary grid counts and both wrap directions checked")


def rank5(columns):
    basis = {}
    for column in columns:
        row = list(column)
        for i, x in enumerate(row):
            if x == 0:
                continue
            if i not in basis:
                basis[i] = [u*pow(x, -1, 5) % 5 for u in row]
                break
            row[:] = [(u-x*v) % 5 for u, v in zip(row, basis[i])]
    return len(basis)


def shifted(vector, amount, root):
    n = len(vector)
    return [v*(root if i < amount else 1) % 5
            for i, v in enumerate(vector[-amount:]+vector[:-amount])]


def split():
    assert 60*2*1024*Q**1025*2**(450+8192+7500) < 2**(48*1024)
    for n in (2, 4):
        mixed = monomial = 0
        for root in (2, -2):
            for slope in product(range(5), repeat=n):
                support = [i for i, x in enumerate(slope) if x]
                if not support:
                    continue
                matrix = [shifted(slope, j, root) for j in range(n)]
                assert rank5(matrix) == n
                if len(support) == 1:
                    monomial += 1
                    continue
                m = 1
                while len({i % (2*m) for i in support}) == 1:
                    m *= 2
                s = support[0] % m
                chosen = [i for i in range(n) if i % (2*m) < m]
                for side in (0, 1):
                    columns = [[col[i] for i in chosen] for j, col in enumerate(matrix)
                               if (j+s)//m % 2 == side]
                    assert rank5(columns) == n//2
                mixed += 1
        print("degree", n, "over F5 both moduli, mixed", mixed, "monomial", monomial)
        assert mixed + monomial == 2*(5**n-1)
    for j in range(10):
        assert sum(i >> j & 1 for i in range(1024)) == 512


def packing():
    failures = {(k, a, b) for k in range(1, 9) for a, b in product(range(k+1), repeat=2)
                if a+b >= max(1, k-2) and 3*a+2*b < k}
    assert failures == {(3, 0, 1)}
    count = 0
    for mask in range(512):
        k = mask.bit_count()
        left = 4-min(k, 4)
        assert 4*left <= 16-2*k+(mask & 1)+(mask >> 8)
        count += 1
    groups = ((1, 2, 3), (4, 5, 6), (7, 8))
    assert sorted(i for group in groups for i in group) == list(range(1, 9))
    for group in groups:
        points = (0,)+group
        assert prod((b-a) % Q for a in points for b in points if a < b) % Q
        assert len(points) <= 4
    print(count, "rank-eight cuts inconclusive, three valid groups at endpoint zero")


def marked():
    count = 0
    for n, k, j in product((1, 2, 3, 6, 12), range(9), range(9)):
        q, t = Fraction(k, 8), Fraction(j, 8)
        for i, mark in product(range(j+1), range(9-k)):
            a, x = Fraction(i, 8), Fraction(mark, 8)
            z = Fraction(1)
            for _ in range(n):
                z = x + q*z
            assert (1-a)*max(0, z-t**n) <= min(1-a, max(0, q-a))+x
            count += 1
    print("marked pooled chord cases", count)


if __name__ == "__main__":
    cube_counts()
    grid()
    split()
    packing()
    marked()
