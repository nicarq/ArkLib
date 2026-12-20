from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import factorial, prod


def digit(d, base=16):
    hits = 0
    for steps in combinations_with_replacement(range(base), d - 1):
        value = list(range(base))
        for step in steps:
            value = [value[j] - value[(j + step) % base] for j in range(base)]
        multiplicity = factorial(d - 1) // prod(
            factorial(i) for i in Counter(steps).values()
        )
        hits += multiplicity * sum(f * f for f in Counter(value).values())
    return Fraction(hits, base ** (d + 1))


def upper(d, low, high, Q=2**32, gap=99, base=16):
    q = Q - gap
    B = base**low
    A = Q // B
    assert A % base**high == 0 and Q == A * B
    D = (d + 1) * (B + gap - 1) // B
    p = digit(d, base)
    bad = Fraction((2**d) * D, A)
    return Fraction(Q, q) ** (d + 1) * (
        bad
        + p**low
        * (p**high + bad * sum(p ** (j - 1) * base**j for j in range(1, high + 1)))
    )


def checks():
    for d, high, bits in [
        (2, 3, 433),
        (3, 3, 274),
        (4, 3, 148),
        (5, 2, 83),
        (6, 2, 39),
    ]:
        u = upper(d, 3, high)
        assert (
            u ** (512 // (2**d)) * 2**bits < 1 <= u ** (512 // (2**d)) * 2 ** (bits + 1)
        )
        print(
            "order",
            d,
            "low",
            3,
            "high",
            high,
            "digit",
            digit(d),
            "bound",
            u,
            "bits for 512",
            bits,
        )
    for d in (2, 3, 4, 5, 6):
        A, B, gap = 16**5, 16**3, 99
        D = (d + 1) * (B + gap - 1) // B
        for count in range(1, d + 2):
            for w in range(count):
                high = count * (B - 1) + gap * (w + 1)
                assert high < (D + 1) * B
                for j in (1, 2, 3):
                    size = A // (16**j)
                    assert (size - D - 1) * B + high < size * B
    print("Real schedule carry margins hold for every vertex size and quotient.")

    base, Q, gap = 2, 32, 1
    q, B = Q - gap, 4
    A = Q // B
    for d in (2, 3):
        D = (d + 1) * (B + gap - 1) // B
        vectors = list(product([0, 1], repeat=d))
        valid = 0
        for inputs in product(range(q), repeat=d + 1):
            digits = [0] * 5
            for vertex in vectors:
                terms = [inputs[0]] + [x for x, b in zip(inputs[1:], vertex) if b]
                w, r = divmod(sum(t // B for t in terms), A)
                actual = sum(terms) % q + gap
                candidate = B * r + sum(t % B for t in terms) + (w + 1) * gap
                if r < A - D:
                    assert actual == candidate
                    for j in (1, 2):
                        radius = A // base**j
                        if r % radius < radius - D:
                            assert r // radius == actual // (radius * B)
                for j in range(5):
                    digits[j] += ((actual >> j) & 1) * (-1) ** sum(vertex)
            valid += not any(digits)
        assert Fraction(valid, q ** (d + 1)) <= upper(d, 2, 2, Q, gap, base)
        print("Exhaustive prime", q, "order", d, "hits", valid, "cubes", q ** (d + 1))


if __name__ == "__main__":
    checks()
