import json
from fractions import Fraction as F
from hashlib import sha256
from itertools import pairwise
from math import ceil
from pathlib import Path

PRICE = 10**26
UNIT = 1000
RATE = F(997296, 10**6)
CELLS = (5, 4, 5, 5, 4)
COUNTS = (80, 144, 32, 240, 16)
CHARGES = (518, 257, 281, 270, 347)
CENTRE = 600
LIMIT = 14336
PAIRS = (
    (25, 14424),
    (36, 12893),
    (50, 11817),
    (66, 11000),
    (80, 10512),
    (120, 9820),
    (160, 9556),
    (200, 9365),
    (300, 9047),
)
CURVE = list(map(int, Path(__file__).with_name("curve.txt").read_text().split()))
END = F(26, 25)
FINAL = F(3, 1), F(9047, 10000), F(99506727359, 10**11)
WIDTH = FINAL[2] / FINAL[1] - END


def g(a):
    assert a >= 0
    x = 50 * a
    i = min(int(x), len(CURVE) - 2)
    return (CURVE[i] + (x - i) * (CURVE[i + 1] - CURVE[i])) / 10**5


def source(name, digest):
    data = Path(name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return json.loads(data)


def schedules():
    values = source(
        "levels.json",
        "dbd8d1cbe48cfd5024a973ed463507739ae2a909f0c505a4b3a7cf4027700d59",
    )
    quotes = source(
        "quotes.json",
        "20e93cb9bf403c24c8bc3e2f67556d7289e0b1731407f85ae2a0a8c7fc594dd5",
    )
    special = list(map(max, zip(*(row[1] for row in quotes), strict=True)))
    assert len(special) == 2401 and len(values) == 2851
    assert PRICE % 16384 == PRICE % 10**9 == 0 and values[-1] == 512 * 10**9
    for i in range(4):
        base = 19264 + 4816 * (i < 2) + 224 * (i in (1, 2)) + CENTRE
        yield [(50 * k - 49 - base, y * PRICE // 10**9) for k, y in enumerate(values)]
    yield [
        ((50 * k - 49 if k else -100000) + 4816 * 4 - CENTRE, y * PRICE // 16384)
        for k, y in enumerate(special)
    ]


def offers(i, steps):
    c = CHARGES[i]

    def visit(left, right, lo, hi):
        j = (left + right) // 2
        x = j * CELLS[i]
        cost, key = max(
            (v - c * max(k - x, 0) ** 6, u) for u, (k, v) in enumerate(steps[lo:hi], lo)
        )
        if left < j:
            yield from visit(left, j - 1, lo, key + 1)
        yield -(-UNIT * cost // PRICE)
        if j < right:
            yield from visit(j + 1, right, key, hi)

    return list(visit(0, LIMIT, 0, len(steps)))


def hull(i, table):
    m = CELLS[i]
    assert (
        len(table) == LIMIT + 1
        and 0 <= table[0]
        and all(x <= y for x, y in pairwise(table))
    )
    points = []
    for j, y in enumerate(table):
        x = m * j
        while len(points) >= 2:
            a, u = points[-2]
            c, v = points[-1]
            if (v - u) * (x - c) < (y - v) * (c - a):
                break
            points.pop()
        points.append((x, y))
    assert 0 == points[0][0] and points[-1][0] == m * LIMIT
    nums = []
    den = []
    slopes = []
    for (x, u), (y, v) in pairwise(points):
        assert 0 <= u <= v
        nums.extend(
            PRICE * (u * (y - x) + (j - x) * (v - u)) // UNIT for j in range(x, y)
        )
        den.extend([y - x] * (y - x))
        slopes.extend([PRICE * (v - u) // UNIT] * (y - x))
    nums.append(PRICE * table[-1] // UNIT)
    den.append(1)
    assert len(nums) == len(den) == len(slopes) + 1 == m * LIMIT + 1
    assert all(s >= 0 for s in slopes)
    assert all(
        n <= PRICE // UNIT * d * table[j]
        for j, (n, d) in enumerate(zip(nums[::m], den[::m], strict=True))
    )
    assert all(
        slopes[x] * den[x + 1] <= slopes[x + 1] * den[x] for x in range(len(slopes) - 1)
    )
    assert all(
        nums[x + 1] * den[x] == (nums[x] + slopes[x]) * den[x + 1]
        for x in range(len(slopes))
    )
    return nums, den, slopes


def intercept(i, steps, lines, ratio, mult):
    nums, den, slopes = lines
    x = 0
    bill = 0
    c = CHARGES[i] * ratio * 100
    for k, v in steps:
        while (
            x < len(slopes)
            and k > x
            and slopes[x] * mult < c * ((k - x) ** 6 - (k - x - 1) ** 6) * den[x]
        ):
            x += 1
        if x:
            assert (
                slopes[x - 1] * mult
                <= c * (max(0, k + 1 - x) ** 6 - max(0, k - x) ** 6) * den[x - 1]
            )
        if x < len(slopes):
            assert (
                slopes[x] * mult
                >= c * (max(0, k - x) ** 6 - max(0, k - x - 1) ** 6) * den[x]
            )
        value = v * 10000 - nums[x] * mult // den[x] - c * max(0, k - x) ** 6
        bill = max(value, bill)
    return ceil(F(bill * 10**10, 10000 * PRICE))


def verify_curve(choices):
    assert len(CURVE) == 53 and CURVE[0] >= 0
    assert all(a <= b for a, b in pairwise(CURVE))
    assert all(a + c >= 2 * b for a, b, c in zip(CURVE, CURVE[1:], CURVE[2:]))
    intervals = []
    for j in range(52):
        a, b = F(j, 50), F(j + 1, 50)
        valid = [
            i
            for i, (k, m, d) in enumerate(choices)
            if g(a) * (d - m * a) >= k and g(b) * (d - m * b) >= k
        ]
        assert valid
        intervals.append(valid[0])
    print("choices by interval", *intervals)
    k, m, d = FINAL
    assert choices[-1][:2] == (k, m) and d <= choices[-1][2]
    assert WIDTH > 0 and g(END) * (d - m * END) >= k
    assert RATE**4096 <= F(1, 65536)
    print("final", k, m, d, "width", WIDTH)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    d = [0] * len(PAIRS)
    prices = []
    for i, steps in enumerate(schedules()):
        table = offers(i, steps)
        prices.append(table)
        lines = hull(i, table)
        fees = [intercept(i, steps, lines, k, p) for k, p in PAIRS]
        print("class", i, "thresholds", len(steps), "intercepts", *fees)
        for j, v in enumerate(fees):
            d[j] += COUNTS[i] * v
    rates = [
        (F(k, 100), F(m, 10000), RATE - F(t, 512 * 10**10))
        for (k, m), t in zip(PAIRS, d, strict=True)
    ]
    verify_curve(rates)
    data = json.dumps(prices).encode()
    print("offers", sha256(data).hexdigest())
    Path("offers.json").write_bytes(data)


if __name__ == "__main__":
    main()
