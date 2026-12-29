import sys
from functools import cache
from pathlib import Path

from rawface import CAPS, MAX_PLANE, ROWS
from replayspectral import run
from spectralbill import TABLE, UNIT, Q, fixed_charge, fixed_tests, scale, setup, up

assert __debug__
M = MAX_PLANE


def unconditional(_, i):
    return TABLE[min(len(TABLE) - 1, i)]


@cache
def affine(price, n, v):
    b = price(n, up(v, 50))
    delta = price(n, up(v + M, 50)) - b
    assert delta >= 0
    cut = max(
        M * b,
        max(
            M * price(n, up(v + x, 50)) - x * delta
            for x in range((-v) % 50 + 1, M + 1, 50)
        ),
    )
    return delta, cut


def slope_charge(lines, caps):
    slopes = sorted((d for d, _ in lines), reverse=True)
    return sum(cut for _, cut in lines) + sum(
        d * (c - p) for d, c, p in zip(slopes, caps, [0] + caps[:-1], strict=True)
    )


def scores(e, test):
    assert len(e) == 5904
    if not test:
        price = unconditional
        primary = set()
        fee = 0
    else:
        t, *_, g, n, b = test
        h, price = table(test)
        fee = Q(g * b * scale + 8 * n * h, t * scale)
        primary = {
            j
            for j in range(300)
            if j // 10 in {12, 13, *range(16, 23)}
            or n >= 126
            and 23 <= j // 10 <= 28
            and j % 10 >= 4
        }
        assert len(primary) == n
    direct = ordinary = capped = 0
    for r in range(64):
        indices = range((r - 30) % 64, 300, 64)
        count = len(primary.intersection(indices))
        lines = []
        maximum = 0
        for a in range(8):
            j = 8 * r + a
            v = (
                sum(e[j:3072:512])
                + 224 * (80 <= j < 272)
                + sum(e[3312 + 8 * i + a] for i in indices if i not in primary)
            )
            direct += price(count, up(v + (e[3072 + j] if j < 240 else 0), 50))
            maximum += price(count, up(v + (M if r < 30 else 0), 50))
            if r in ROWS:
                lines.append(affine(price, count, v))
        capped += maximum * M
        ordinary += (
            min(maximum * M, slope_charge(lines, CAPS)) if lines else maximum * M
        )
    assert ordinary <= capped and direct * M <= capped
    return tuple((fee + Q(v, M * UNIT)) / 512 for v in (direct * M, ordinary, capped))


@cache
def table(test):
    return setup(*test[:6])


def check():
    assert len(CAPS) == 8 and CAPS == sorted(CAPS)
    assert sum(1 for j in range(512) if 80 <= j < 272) == 5904 - 5712
    for r in (0, 1, 23, 49, 50, 50042, 140299, 156780):
        for k in range(4):
            price = table(fixed_tests[0])[1]
            d, c = affine(price, k, r)
            assert c == max(M * price(k, up(r + x, 50)) - d * x for x in range(M + 1))
    testdata = [(j * 10943 + 101) % M for j in range(5712)] + [224] * 192
    for t in fixed_tests:
        assert scores(testdata, t)[0] == fixed_charge(t)(testdata)
    assert scores(testdata, None)[0] == Q(
        sum(unconditional(0, up(sum(testdata[j::512]), 50)) for j in range(512)),
        512 * UNIT,
    )
    print("synthetic", tuple(map(float, scores(testdata, None))))


def replay(path):
    rows = {s.name: run(s) for s in path.iterdir() if (s / "L3_n0_input.i8").exists()}
    assert rows
    print(path, len(rows))
    for test in (None, *fixed_tests):
        values = {s: scores(e, test) for s, e in rows.items()}
        print(0 if not test else test[7], end=" ")
        for i in range(3):
            best, name = max((v[i], s) for s, v in values.items())
            print(
                sum(v[i] <= Q(39, 40) for v in values.values()),
                float(best),
                name,
                end=" ",
            )
        print()


if __name__ == "__main__":
    check()
    for path in map(Path, sys.argv[1:]):
        replay(path)
