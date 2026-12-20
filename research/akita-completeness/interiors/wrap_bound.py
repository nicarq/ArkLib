from fractions import Fraction as F
from math import comb
from pathlib import Path


def candidate_moment(d, numbers):
    c = sum(comb(d, j) * numbers[j] for j in range(d + 1)) / 2**d
    q = 2**32 - 99
    p = F(2**32, q) ** (d + 1) * (F(99 * (d + 1), 2**24) + c * numbers[6] ** 3)
    return c, p


def check():
    counts = {}
    root = Path(__file__).resolve().parent
    for row in (root / "direct.log").read_text().splitlines():
        d, j, h = row.split()
        d, j, h = map(int, (d, j, h))
        assert (d, j) not in counts
        counts[d, j] = F(h, 256 ** (d + 1))
    for d, raw, choices, net in [(4, 200, 180 * 2**512, 135), (5, 122, 198, 121)]:
        c, p = candidate_moment(d, [counts[d, j] for j in range(7)])
        assert (
            p ** (512 // (2**d)) * 2**raw < 1 <= p ** (512 // (2**d)) * 2 ** (raw + 1)
        )
        assert p**256 * choices * 2 ** (net * (2 ** (d - 1))) < 1
        print(
            "d",
            d,
            "candidate count upper",
            c,
            "digit equality bound",
            p,
            "raw bits",
            raw,
            "after choices",
            net,
        )
    for d in (4, 5):
        A, B, g = 256, 16**6, 99
        Q = A * B
        for s in range(1, d + 2):
            assert s * (B - 1 - g) + g * s < s * B
            for w in range(s):
                for r in range(A):
                    for t in (0, s * (B - 1 - g)):
                        z = (w * A + r) * B + t
                        real = z % (Q - g) + g
                        h = z // (Q - g)
                        assert h in (w, w + 1)
                        if h != w:
                            assert r >= A - s + 1
                        assert real % B == (t + g * (1 + h)) % B
        print("all upper and lower carry endpoints hold for order", d)


if __name__ == "__main__":
    check()
