from fractions import Fraction as F
from math import ceil

from activation import bound, density, knee, selection

from certificate import (
    S,
    alpha,
    budgets,
    cells,
    centers,
    coefficients,
    correction,
    d,
    den,
    deterministic,
    g,
    gamma,
    grid,
    offset,
    prices,
    qf,
    unsplit,
)

first_late_column = (32 * 256) // 6
assert first_late_column == 1365 and first_late_column >= 640
assert all(any((8 * j + p) % 11 < 10 for p in range(8)) for j in range(11))
assert (F(2**32, qf) * F(1, 8)) ** 256 < F(1, 2**767)
family = {27: [], 28: []}
late = []
for i in range(1024):
    h = (16768 + 11 * i) // 256
    windows = {(15808 + 128 * h + 64 * half) // 1024 for half in (0, 1)} - {29}
    assert all((15808 + 128 * h + 64 * half) % 1024 <= 960 for half in (0, 1))
    assert windows <= set(range(23, 29))
    assert bool(windows) == (h <= 108)
    if h < 96:
        assert 65 <= h <= 95
        continue
    assert min((11 * i + t) // 8 for t in range(11)) >= 640
    available = set()
    for t in range(11):
        j = (16768 + 11 * i + t) % 256
        b = 3 * j // 64
        if b in (0, 1, 2, 3, 4, 5, 10, 11) and 3 * j % 64 <= 61:
            assert 48 * j // 1024 == (48 * j + 47) // 1024 == b
            assert all(
                not 128 <= x // 48 <= 194 for x in range(1024 * b, 1024 * b + 1024)
            )
            available.add(b)
    if not windows:
        assert h == 109 and available
        late.append(i)
    elif not available and len(windows) == 1:
        family[next(iter(windows))].append(i)

for b, rows in [*family.items(), (29, late)]:
    busy = {11 * (i % 128) + d0 for i in rows for d0 in range(11)}
    free = set(range(4, 10))
    for i in rows:
        h = (16768 + 11 * i) // 256
        start = 12288 + 32 * h
        assert start // 1024 == (start + 31) // 1024 == 15
        assert start % 1024 == 32 * (h - 96)
        for a in range(4, 10):
            taps = {64 * a + 2 * (h - 96) + j for j in (0, 1)}
            if taps & busy:
                free.discard(a)
    print("window", b, "eligible source rows", len(rows), "free outputs", sorted(free))
    assert len(free) >= (6 if b == 29 else 4)

cap = 5100000
extra_cap = 4760000
total_cap = 272 * cap
assert 120 * extra_cap == 112 * cap
assert total_cap == 80 * 17340000
assert knee + total_cap < S / d
assert d * g <= 5 * alpha * unsplit * (S - d * (knee + total_cap))

loss = {}
for i, psi in enumerate(budgets):
    a, _, c = centers[i]
    counts = dict.fromkeys([cap, 17340000, -cap, -extra_cap], 0)
    for t, n in enumerate(grid):
        polynomial = F(
            sum(
                k * (t - 4816) ** j * 400 ** (4 - j)
                for j, k in enumerate(coefficients[i])
            ),
            den,
        )
        whole = max(0, prices[i][t] - a)
        any_price = max(whole, polynomial - c - offset[i])
        for key in counts:
            paid = whole if key > 0 else any_price
            remaining = psi[t] - paid / unsplit
            assert remaining >= 0
            counts[key] += n * max(0, abs(key) - int(remaining))
    for key, value in counts.items():
        loss[key, i] = F(value, 16**128)

early = sum(loss[17340000, i] for i in cells[960:1040])
late = sum(loss[cap, i] for i in cells[1040:1120])
late += max(
    sum(loss[cap, i] for i in cells[80 * b : 80 * b + 80]) for b in range(19, 23)
)
extra = max(
    112 * max(loss[-cap, i] for i in range(4)),
    128 * max(loss[-extra_cap, i] for i in range(4)),
)
shortfall = ceil(density * max(early, late + extra))
print("grid deficit ceilings", ceil(early), ceil(late), ceil(extra))
print("selected shortfall ceiling", shortfall)
exception = selection * (
    F(1, 2**128)
    + F(24, qf**4)
    + F(3, qf**1024)
    + F(3, 2**767)
    + F(1, 2**129)
    + F(2, 2**19450)
)
assert exception < F(1, 2**90)
assert 20 * qf**64 * F(33**2, qf) ** 1024 < F(1, 2**19450)
answer = (
    bound
    - 5 * gamma * d / g * (total_cap - shortfall)
    + correction
    + deterministic * (F(1, 2**76) + exception)
)
print("support comparison ppb", ceil(answer * 10**9))
assert ceil(answer * 10**9) == 12349861986
