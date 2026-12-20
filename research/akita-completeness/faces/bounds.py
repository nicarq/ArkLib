from fractions import Fraction as F
from math import comb
from pathlib import Path

Q = 2**32
q = Q - 99
root = Path(__file__).resolve().parent
orders = range(3, 8)


def costs():
    values = {}
    for line in (root / "faces.log").read_text().splitlines():
        d, n, a, b, u, v, w = map(int, line.split())
        assert d not in values and n == comb(128 + d - 1, d - 1)
        assert a == 256 ** (d - 1) and b == 128 ** (d - 1)
        assert 0 < u < a * 256**2 and 0 < v < b * 2**30 and 0 <= w < b * 256**2
        p = F(u, a * 256**2)
        c = F(v, b * 256**2)
        r = F(w, b * 256**2)
        values[d] = F(Q, q) ** (d + 1) * (F(99 * (d + 1), 16**6) + r + c * p**3)
    assert list(values) == list(orders)
    return values


def verify():
    values = costs()
    for d, limit in zip(orders, [24335, 12677, 4759, 3614, 3272], strict=True):
        assert values[d] < F(limit, 10**6)
        assert 2 * (15 * 2 ** (d - 1)) ** 2 < q
        print("order", d, "upper", values[d])
    for d, n, choices, bits in [
        (4, 512, 180 * 2**512, 169),
        (5, 512, 198, 123),
        (5, 512, 180 * 2**512, 107),
        (6, 1024, 7 * 7, 129),
        (6, 1024, 10 + 7 * 7, 129),
        (6, 1024, 7 * comb(2048, 1024), 97),
        (7, 2048, 7, 132),
        (7, 1700, 7 * comb(2048, 1700), 99),
    ]:
        v = values[d] ** n * choices
        assert v * 2 ** (bits * 2**d) < 1
        print(
            "groups",
            d,
            "words",
            n,
            "choices bits",
            (choices - 1).bit_length(),
            "mean bits",
            bits,
        )


if __name__ == "__main__":
    verify()
