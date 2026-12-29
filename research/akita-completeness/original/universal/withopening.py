from fractions import Fraction as F

from tilt9 import check, q

assert __debug__


def strict():
    c = [640 + j for j in range(1024)]
    b = [j for j, i in enumerate(c) if i // 5 == 268]
    assert b == list(range(700, 705))
    touched = {i // 8 for j in b for i in range(11 * j, 11 * (j + 1))}
    assert touched == set(range(962, 970))
    assert all(
        256 <= i - 706 < 640 and (i - 706) // 5 != 268 and c[i - 640] == i
        for i in touched
    )


def loss():
    total = F(0)
    for a in range(1, 7):
        for b in range(1, 7):
            d = a + b
            if d == 2:
                continue
            for i in (0, 1):
                for j in (0, 1):
                    e = d + i + j
                    free = 64 * (4 * d + 2 * e)
                    columns = e - 1
                    price = F(2 ** ((512 * 7 + 10) * columns), q ** (free - 511))
                    total += price
    total += F(2 ** (6 * 512), q**512) + F(1, q**256)
    total += F(1 + 12 * q ** (511 + 64), q**1024)
    assert total * 2 ** (2 * 4000) < 1
    assert total * 2 ** (2 * (2600 + 40)) < F(1, 2**2700)
    assert 2 ** (499 + 179 + 16 + 1900) < 2**2700
    print("conditional V second moment below 2^-8000")


if __name__ == "__main__":
    strict()
    check()
    loss()
