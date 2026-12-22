from fractions import Fraction as F
from math import ceil

from tailsingle import evaluate, numerator, poly

M = 1024 * 14336
baseline = 768 * 14336 + 256 * 4816
cancellation = F(1, 2**128) / F(9967207174, 10**10)
factor = F(10**10, 10**10 - 15)
tot = 7546758
remaining = tot - 256 * 4817


def hull():
    x = {}
    for d in range(1, 9):
        _, q = poly(d)
        tail = [evaluate(q, t) for t in range(9521)]
        assert all(y >= 0 for y in tail)
        for t in list(range(0, 9501, 50)) + [9520]:
            a, b = 0, 1
            for i in range(t + 1, 9521):
                u = tail[i]
                if not u:
                    b = 0
                    break
                if (i - t) * b > a * u:
                    a, b = i - t, u
            if not b:
                continue
            for name, h in [("T1", -1), ("T0", 4)]:
                val = F(a, b) * numerator(d, h)
                x[name, t] = min(x.get((name, t), (F(10**40), 0)), (val, d))
    return x


def verify(x):
    for i in range(1024):
        a = {(33 * i + 3 * j) % 64 for j in range(11)}
        assert len(a) == 11
        for r in range(8):
            b = {(28 + 8 * r + j) % 64 for j in range(8)}
            assert len(b) == 8 and len(a - b) >= 8
    for (name, t), (v, d) in x.items():
        _, q = poly(d)
        u = numerator(d, 4 if name == "T0" else -1)
        a = v.numerator * u.denominator
        b = v.denominator * u.numerator
        assert all((i - t) * b <= evaluate(q, i) * a for i in range(t + 1, 9521))


def lines(x):
    for p in map(
        F,
        [
            "1",
            "0.9",
            "0.75",
            "0.5",
            "0.25",
            "0.1",
            "0.05",
            "0.01",
            "0.001",
            "0.0001",
            "0.00001",
            "0.000001",
            "0.0000001",
            "0.00000001",
            "0.000000001",
            "0.000000000001",
            "0.000000000000001",
        ],
    ):

        def pick(n, p=p):
            return min(
                (p * t + factor * v, t, d, v) for (c, t), (v, d) in x.items() if n == c
            )

        _, a, d, r = pick("T1")
        _, b, f, s = pick("T0")
        T = baseline + 128 * (a + b)
        H = 128 * factor * (r + s) + (M - T) * cancellation
        assert 0 < T <= M and H > 0
        event = min(F(tot), p * T + H, p * (T - 768 * 14336) + H + remaining)
        yield p, a, d, b, f, T, H, event


def run():
    x = hull()
    verify(x)
    table = []
    for p, a, d, b, f, T, H, event in lines(x):
        limit = min(tot / p, T + H / p, (T - 768 * 14336) + (H + remaining) / p)
        print(
            "mass",
            str(p),
            "T1",
            a,
            d,
            "T0",
            b,
            f,
            "cut",
            T,
            "excess<=",
            ceil(H * 10**14) / 10**14,
            "tail at",
            ceil(limit),
        )
        table.append([str(p), a, d, b, f, T, str(H), ceil(limit)])
    assert table


if __name__ == "__main__":
    run()
