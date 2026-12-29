from collections import Counter
from fractions import Fraction as R
from math import comb, log2

from bankrank import prior
from critical import price as linear
from rawface import eta, q

assert __debug__


def compute(ws, price, fixed=0, multiplier=7):
    a = [1]
    out = []
    for n in range(1, 9):
        for w in ws:
            c = Counter(w * i * i for i in range(-8, 8))
            b = [0] * (len(a) + 64 * w)
            for i, v in enumerate(a):
                if v:
                    for j, h in c.items():
                        b[i + j] += v * h
            a = b
        cnt = 0
        for i in range(len(a) - 1, -1, -1):
            cnt += a[i]
            if cnt * 2**price > 16 ** (n * len(ws)):
                break
        out.append((i + fixed * 64 * n) * multiplier)
    return out


def line(ws, caps):
    return (
        sum(
            R(
                comb(8, n) * sum(h[b // 28 - 64 * (8 - sum(ws)) * n + 1 :]),
                16 ** (4 * n),
            )
            for n, (h, b) in enumerate(zip(linear(ws), caps, strict=True), 1)
        )
        * eta**4
    )


def price(caps, bits):
    Q = q**4
    l = line([2, 2, 2, 1], caps)
    g = line([2, 2, 2, 2], caps)
    regular = 12 * 16 * 86**2 * 4**16 * 255 * eta**16 * R(1, 2**bits)
    singular = (
        12 * 16 * 4 * (R(36 * 46, Q**2) + R(36 * 8**3 * 2**4, Q) * (16 * l + 70 * g))
    )
    return regular, singular


RESPONSE = [14336, 28672, 43008, 56294, 67396, 77658, 87353, 96642]
if __name__ == "__main__":
    bits = 225
    assert compute([2] * 14 + [1] * 2, bits, 2) == RESPONSE
    d = [v - u for u, v in zip([0] + RESPONSE[:-1], RESPONSE, strict=True)]
    assert d == sorted(d, reverse=True)
    assert 86 == comb(8, 4) + 16
    a, b = price(RESPONSE, bits)
    constants = R(192 * 18, 2**48 * q**4)
    assert constants < R(1, 2**164)
    total = a + b + sum(prior()) + constants
    print(RESPONSE, *[-log2(v) for v in (a, b, total)])
    assert total < R(1, 2**145)
