from candidate import combine, stamp
from stronger import gains, coverage
from total import *

GOAL = 6292232
LATE = 8 * 2309


def sparse_gains():
    assert {(16768 + 11 * i + u) // 256 for i in (97, 103) for u in range(11)} == {69}
    assert all((16768 + 11 * i) // 256 > 81 for i in (836, 1022))
    assert divmod(50688 + 65536 + 8192, 2048) == (188 - 128, 1536)
    assert 4 * 128 == 2048 - 1536
    assert all(832 + j == (48 * 188 + j) % 1024 for j in range(8))
    assert F(2**2304, Q**230) + F(1, 2**12000) < F(1, 2**5000)
    assert 2310 * (1 - F(1, 2**5000) - F(1 + Q // 4096, Q)) > 2309
    assert 2 * F(8**2048, Q**2048) < F(1, 2**50000)
    for R in range(1, 28):
        ratio = F(Q * 16 ** (16 * (1 + R)), Q ** max(8, 4 * R))
        assert ratio / (1 - ratio) < F(1, 2**31)
    assert (F(2**32, Q) ** 128) * F(1, 2**49) < F(1, 2**48)
    assert F(85, 2) * 224 * (F(1, 2**24) + F(1, 2**30)) < 1


def verify():
    sparse_gains()
    assert min(gains(True))[0] > GOAL
    records = []
    for v, i, r, tag, _ in gains(False):
        if v >= GOAL:
            continue
        assert i in (97, 103, 836, 1022)
        assert combine(i, -1, r, tag) == v
        assert tag and r < 55 and r % 8 == 5
        primary = stamp(i)
        products = coverage(i // 128, False)
        mask0 = mask([24, 52])
        assert all(
            m & mask0 == 0
            for m in primary + (W[5], TAIL, FF[int(i >= 256)], CORE, Q1, E109, EARLY)
        )
        assert all(m & mask0 == 0 for _, m in products)
        if i < 384:
            extra = 16 * 9519
        else:
            extra = 16 * 2266
        next_value = min((combine(i, j, r, tag), j) for j in range(i + 1, 1024))
        assert next_value[0] >= GOAL
        single = v + LATE + extra
        assert single >= GOAL
        records.append((single, i, r, next_value[0], next_value[1]))
    print("layouts needing a case split", len(records), "least single", min(records))
    print("second active row", min((g, i, j, r) for _, i, r, g, j in records))
    error = FIRST * GOAL + SECOND * 16 * sum(g for _, g in A1)
    print(
        "gain",
        GOAL,
        "error",
        ceil(error),
        "raw",
        ceil(C - GOAL + error),
        "selected",
        ceil((C - GOAL + error / P0) / P1),
    )
    assert ceil((C - GOAL + error / P0) / P1) == 8388220
    p0 = 1 - F(525779, 10**9)
    p1 = 1 - F(17272, 10**14)
    selected = (C - GOAL + error / p0) / p1
    assert selected <= 8388219 < 8192 * 1024
    print("full-scale pass estimates, selected", ceil(selected))


if __name__ == "__main__":
    verify()
