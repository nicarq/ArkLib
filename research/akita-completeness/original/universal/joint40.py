import json
import sys
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path

assert __debug__


def join(a, b):
    return [
        sum(comb(j, k) * a[k] * b[j - k] for k in range(j + 1)) for j in range(len(a))
    ]


def repeat(a, n):
    if n == 1:
        return a
    if n % 2:
        return join(a, repeat(a, n - 1))
    z = repeat(a, n // 2)
    return join(z, z)


def ratio(a, j, threshold):
    p = [1]
    q = []
    norm = 0
    for r in range(j + 1):
        m = [sum(x * a[i + t] for t, x in enumerate(p)) for i in range(r + 1 + (r < j))]
        assert all(x == 0 for x in m[:r])
        sq = m[r]
        assert sq > 0 and p[r] == 1
        if r == j:
            coeff = [
                sum(p[i] * comb(i, t) * threshold ** (i - t) for i in range(t, j + 1))
                for t in range(j + 1)
            ]
            assert min(coeff) > 0
            den = lcm(*(x.denominator for x in p))
            return Q(coeff[0] ** 2, sq), (
                [int(x * den) for x in p],
                int(coeff[0] * den),
            )
        alpha = Q(sum(x * m[i + 1] for i, x in enumerate(p)), sq)
        beta = Q(sq, norm) if norm else 0
        q, p = (
            p,
            [
                x - alpha * y - beta * z
                for x, y, z in zip([0] + p, p + [0], q + [0, 0], strict=True)
            ],
        )
        norm = sq
    raise AssertionError


def verify(path):
    prices = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    assert [x for x, _ in prices] == list(range(0, 143101, 50))
    a = [sum((2 * x * x - 43) ** i for x in range(-8, 8)) for i in range(41)]
    assert all(x % 16 == 0 for x in a)
    a = [x // 16 for x in a]
    b = [x << i for i, x in enumerate(a)]
    block = join(join(a, b), join(b, b))
    columns = [
        4 + (j < 240) + len(range((j // 8 - 30) % 64, 300, 64)) for j in range(512)
    ]
    assert set(columns) == {9, 10}
    total = [1] + [0] * 20
    budget = 512 * 975000000
    price = Q(0)
    polys = {}
    for n, count, w, cutoff, bound, bits in (
        (9, 432, 26, 94000, 158063620, 153),
        (10, 80, 35, 100000, 480842234, 152),
    ):
        assert columns.count(n) == count
        center = 4816 * n + 1024
        assert (
            max(y - w * max(0, x - 49 - center) ** 2 for x, y in prices if x <= cutoff)
            == bound
        )
        z = repeat(block, n * 32)
        local, polys[n] = ratio(z, 20, 2 * (cutoff - center))
        assert local >= 2**bits
        total = join(total, repeat([x * w**i for i, x in enumerate(z[::2])], count))
        budget -= count * bound
        price += count / local
    combined, polys[0] = ratio(total, 10, 4 * budget)
    assert combined >= 2**141
    price += 1 / combined
    assert 32 * price * 2**136 < Q(988, 1000)
    assert 4 * budget == 1569796549760
    print("threshold", 4 * budget, "reference charge x 2^136", float(price * 2**136))
    return columns, polys, price


def evaluate(p, v):
    y = 0
    for x in reversed(p):
        y = y * v + x
    return y * y


def charge(columns, polys, e, h):
    assert len(e) == 5904
    wh = {9: 26, 10: 35}
    local = {9: 0, 10: 0}
    S = 0
    for j, n in enumerate(columns):
        x = sum(e[j:5712:512])
        b = 224 * (80 <= j < 272)
        c = 4816 * n + (1024 if h is None else h + b)
        z = 2 * (x + b - c)
        local[n] += evaluate(polys[n][0], z)
        S += wh[n] * z * z
    return Q(evaluate(polys[0][0], S), polys[0][1] ** 2) + sum(
        Q(local[n], polys[n][1] ** 2) for n in local
    )


def replay(columns, polys, price, path):
    data = [json.loads(line) for line in path.read_text().splitlines()]
    for h in (None, 224):
        v = [
            charge(columns, polys, e, h)
            for src, e, *_ in data
            if any(Path(src).read_bytes())
        ]
        print(
            "high allowance",
            h,
            "nonzero",
            len(v),
            "pass",
            sum(y <= 32 * price for y in v),
            "max x 2^136",
            float(max(v) * 2**136),
            "mean x 2^136",
            float(sum(v) * 2**136 / len(v)),
        )


if __name__ == "__main__":
    info = verify(Path(__file__).resolve().parents[1] / "l3" / "fourier.txt")
    if sys.argv[1:]:
        replay(*info, Path(sys.argv[1]))
