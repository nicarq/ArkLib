import sys
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path

from replayspectral import run
from spectralbill import UNIT, Q, fixed_charge, fixed_tests, scale, setup, up

assert __debug__
RESP = (*range(6), 10, 11)
FIXED = {
    i
    for i in range(300)
    if i // 10 in {12, 13, *range(16, 23)} or 23 <= i // 10 <= 28 and i % 10 >= 4
}
GROUPS = [tuple(i for i in range(300) if i % 64 == z) for z in range(64)]
H, cost = setup(26, 11, 5, 12, 4, 4)
FEE = Q(21 * 150 * scale + 1200 * H, 26 * scale)


def options(z):
    return tuple(i for i in GROUPS[z] if i // 10 in RESP)


def row_costs(e):
    assert len(e) == 5904
    answer = []
    for z, indices in enumerate(GROUPS):
        choices = options(z)
        n = len(FIXED.intersection(indices))
        assert 1 <= n <= n + len(choices) <= 4
        base = []
        for a in range(8):
            j = 8 * ((30 + z) % 64) + a
            base.append(
                sum(e[j:3072:512])
                + (e[3072 + j] if j < 240 else 0)
                + 224 * (80 <= j < 272)
                + sum(e[3312 + 8 * i + a] for i in indices if i not in FIXED)
            )
        prices = {}
        for mask in product((0, 1), repeat=len(choices)):
            taken = tuple(i for i, s in zip(choices, mask, strict=True) if s)
            prices[mask] = sum(
                cost(
                    n + len(taken), up(v - sum(e[3312 + 8 * i + a] for i in taken), 50)
                )
                for a, v in enumerate(base)
            )
        answer.append(prices)
    return answer


def extrema(costs):
    remains = Counter({r: 10 for r in RESP})
    dp = {(0,) * 8: (0, 0, 1)}
    for z, row in enumerate(costs):
        rows = tuple(i // 10 for i in options(z))
        remains.subtract(rows)
        dp2 = {}
        for state, (lo, hi, count) in dp.items():
            for mask, price in row.items():
                counts = list(state)
                for r, flag in zip(rows, mask, strict=True):
                    counts[RESP.index(r)] += flag
                if any(not 3 - remains[r] <= counts[RESP.index(r)] <= 3 for r in rows):
                    continue
                new = tuple(counts)
                p = lo + price
                q = hi + price
                old = dp2.get(new, (p, q, 0))
                dp2[new] = (min(old[0], p), max(old[1], q), old[2] + count)
        dp = dp2
    ((state, (lo, hi, count)),) = dp.items()
    assert state == (3,) * 8 and count == 120**8
    return tuple((FEE + Q(v, UNIT)) / 512 for v in (lo, hi))


def check():
    assert H == 107387904 and len(FIXED) == 126
    coeffs = [13 * (i % 10) - 5 * (i // 10) for i in range(300)]
    margins = []
    for z in range(64):
        margins.append(
            {
                m: sum(flag * coeffs[i] for flag, i in zip(m, options(z), strict=True))
                for m in product((0, 1), repeat=len(options(z)))
            }
        )
    assert extrema(margins) == tuple(
        (
            FEE
            + Q(sum(sum(sorted(coeffs[10 * r : 10 * r + 10])[ix]) for r in RESP), UNIT)
        )
        / 512
        for ix in (slice(0, 3), slice(7, 10))
    )
    e = [(i * 10943 + 101) % 8601 for i in range(5712)] + [224] * 192
    prices = row_costs(e)
    lo, hi = extrema(prices)
    for b in range(10):
        taken = FIXED | {10 * r + (r + b + a) % 10 for a in range(3) for r in RESP}
        counts = Counter((i + 30) % 64 for i in taken)
        rem = [0] * 512
        for ix, v in enumerate(e):
            if ix < 3312 or ix >= 5712 or (ix - 3312) // 8 not in taken:
                rem[ix % 512] += v
        direct = sum(cost(counts[i // 8], up(v, 50)) for i, v in enumerate(rem))
        assert direct == sum(
            prices[z][tuple(int(i in taken) for i in options(z))] for z in range(64)
        )
        assert lo <= (FEE + Q(direct, UNIT)) / 512 <= hi
    print("synthetic band extrema", float(lo), float(hi))


def evaluate(paths):
    tests = list(map(fixed_charge, fixed_tests))
    for path in paths:
        data = {}
        for item in sorted(path.iterdir()):
            file = item / "L3_n0_input.i8"
            if not file.exists():
                continue
            record = run(item)
            values = tuple(test(record) for test in tests) + extrema(row_costs(record))
            data[item.name] = (sha256(file.read_bytes()).hexdigest(), values)
        assert data
        print(path, len(data), len({d for d, _ in data.values()}))
        for k in range(4):
            pairs = sorted((values[k], s) for s, (_, values) in data.items())
            print(
                k,
                sum(v <= Q(39, 40) for v, _ in pairs),
                [(float(v), s) for v, s in (pairs[0], pairs[-1])],
            )


if __name__ == "__main__":
    check()
    evaluate(map(Path, sys.argv[1:]))
