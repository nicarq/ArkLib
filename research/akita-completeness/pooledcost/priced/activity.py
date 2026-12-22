from fractions import Fraction as F
from functools import cache
from json import dumps
from event_lists import CAPS, ETA4, J4, ROOT, carried, full, high_shape, t, upper_root
from shifts import LARGE, ORDERS, Marginal, kernel, load_rates
from middlepartial.low_projection import unit, c


BITS = {15: 13, 17: 26, 19: 36, 21: 46, 25: 61}
OUTSIDE = (0, 19, 38, 57, 76, 96)
PLAN = (
    1005,
    1001,
    997,
    985,
    977,
    965,
    957,
    941,
    929,
    913,
    905,
    897,
    885,
    873,
    865,
    849,
)


def windows(missing):
    for absent, outside in enumerate(OUTSIDE):
        if 24 * absent > missing:
            break
        loss = missing - outside
        k, h = max((max(0, 4 - loss // (45 - h)), h) for h in (17, 19, 21, 25))
        yield Marginal(5 - absent, k, BITS[h] if k else 0)


def layout():
    labels = [[] for _ in range(256)]
    for i in range(1024):
        for j in range(11):
            row, col = divmod(16768 + 11 * i + j, 256)
            labels[col].append((row, i))
    for seq in labels:
        assert len(seq) == len({r for r, _ in seq}) == len({i for _, i in seq}) == 44
    for start in range(32):
        assert len({i for col in labels[start::32] for _, i in col}) == 8 * 44
    for w in range(1024):
        cols = [z // 48 for z in range(w, 12288, 1024) if z // 16 % 3 == 0]
        assert cols == list(range(cols[0], 256, 64)) and len(cols) == 4
        assert len({i for col in cols for _, i in labels[col]}) == 4 * 44
        rows = [(1024 * b + w - 15808) // 128 for b in range(24, 29)]
        assert min(rows) >= 68 and max(rows) <= 108
        used = set()
        low = {i for col in cols for _, i in labels[col]}
        gaps = []
        for r in rows:
            meeting = {i for col in labels for a, i in col if a == r}
            assert len(meeting) >= 24 and not meeting & used
            used.update(meeting)
            gaps.append(len(meeting - low))
        for q, budget in enumerate(OUTSIDE):
            assert sum(sorted(gaps)[:q]) >= budget
    print("low labels per channel, paired high labels, late rows per side", 176, 352, 5)


@cache
def raw_moments(bits):
    assert full.high.DENSITY == t.DENSITY == F(201, 200)
    moments = {k: (u, r) for k, r, u, _ in full.high.moments()}
    values = []
    for k, row in moments.items():

        def axis(i, cap):
            v = row[i]
            w = moments[2 * k][i] if 2 * k in moments else cap**k * v
            return v + t.root(t.DENSITY * w, 2, 10**6) / 2**bits

        values.append((k, axis(0, 14336), axis(1, 103000)))
    return values


@cache
def resource(p, bits):
    moments = raw_moments(bits)
    return (
        min(14336, min(t.root(u / p, k) for k, u, _ in moments)),
        min(103000, min(t.root(v / p, k) for k, _, v in moments)),
    )


@cache
def high(p, missing):
    p = min(p, F(1, 8))
    other = full.cells(p, False)
    bounds = []
    for h, bits in BITS.items():
        count = max(0, 8 - missing // (45 - h))
        bounds.append(high_shape((resource(p, bits), *other[1:]), False, count))
    return tuple(map(min, zip(*bounds, strict=True)))


@cache
def middle_means(p, case):
    rates = load_rates(p)
    y = list(kernel(case, 0, 1))
    for m in range(1, 5):
        for i in range(m, 5):
            y[i] += min(
                rates[s] * kernel(case, m, s)[i] for s in ORDERS if m * s <= LARGE
            )

    return y


@cache
def error(k, missing):
    value = unit(k, 1)
    if missing < 120:
        return value
    h = 44 - (missing - OUTSIDE[5]) // 4
    assert h >= 8
    return value + c.low.radical(c.low.bias(h)) * sum(
        sum(row[1:]) for row in c.low.absolute(k)
    )


def event(p, cases, missing):
    height, r = high(p, missing)
    rates = load_rates(p)

    def moment(k):
        x = 2 * upper_root(c.low.reference()[k] + error(k, missing) * rates[2], k)
        middle = upper_root(max(middle_means(p, case)[k] for case in cases), k)
        fee = carried.LOW * (x + 16 * middle)
        extra = {1: 0, 2: F(98015, 10**5) * r + F(184961, 10**5), 4: ETA4 * r + J4}[k]
        return t.up(x + middle + fee + extra)

    return tuple(
        min(a, b)
        for a, b in zip(
            [moment(k) for k in (1, 2, 4)] + [t.up(height)], CAPS, strict=True
        )
    )


def main():
    assert __debug__
    layout()
    rows = []
    for live in PLAN:
        missing = 1024 - live
        cases = tuple(windows(missing))
        assert all(1 <= case.late + case.low <= 9 for case in cases)
        vals = [event(p, cases, missing) for p in t.GRIDP]
        print(
            "live, retained blocks and mass-one means",
            live,
            [(c.late, c.low, c.bits) for c in cases],
            *map(str, vals[0]),
            flush=True,
        )
        rows.append(
            [live, False, False, [[int(z * t.SCALE) for z in row] for row in vals]]
        )
    (ROOT / "active.json").write_text(dumps(rows) + "\n")


if __name__ == "__main__":
    main()
