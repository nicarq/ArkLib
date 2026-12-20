from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

Q = 2**32-99
RADIX = 16
DEPTH = 4


def permutations(values):
    total = 1
    left = len(values)
    for x in set(values):
        n = values.count(x)
        total *= comb(left, n)
        left -= n
    return total


def one_digit(order):
    good = total = 0
    for steps in combinations_with_replacement(range(9), order):
        weight = permutations(steps) << sum(0 < h < 8 for h in steps)
        differences = list(range(RADIX))
        for h in steps:
            differences = [x-y for x, y in zip(differences, differences[h:]+differences[:h])]
        total += weight*RADIX
        good += weight*differences.count(0)
    assert total == RADIX**(order+1)
    return Fraction(good, total)


def upper(order):
    p = one_digit(order)
    fee = sum(p**(i-1) * Fraction(2**order*((100+order)*RADIX**i+2), Q)
              for i in range(1, DEPTH+1))
    return p**DEPTH + fee


def check():
    for order, words, bits in [(3, 512, 194), (4, 1024, 223), (5, 1024, 131), (6, 2048, 124)]:
        p = upper(order)
        half_moment = 2**(order-1)
        assert p**(words//2)*2**(bits*half_moment) < 1
        assert p**(words//2)*2**((bits+1)*half_moment) >= 1
        print("groups", order, "one digit", one_digit(order), "four levels including rounding", p)
        print(words, "words, mean absolute bias below 2^-"+str(bits))


if __name__ == "__main__":
    check()
