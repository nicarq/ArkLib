from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

assert __debug__


def geometry(row, b, reverse):
    packets = {}
    for i in range(9):
        for c in range(256):
            a = 256 * (4 + 8 * (row - 16) + i) + c - 16768
            if a >= 0:
                packets.setdefault(a // 11, []).append((i, c))
    starts = [0] * 64
    stops = [0] * 9
    for entries in packets.values():
        if not all(c // 64 == b for _, c in entries):
            continue
        i = entries[0][0]
        assert all(j == i for j, c in entries)
        x = sorted(63 - c % 64 if reverse else c % 64 for j, c in entries)
        assert x == list(range(x[0], x[-1] + 1))
        assert x[-1] - x[0] == 10 or x[0] == 0 or x[-1] == 63
        assert not starts[x[0]] >> i & 1
        starts[x[0]] |= 1 << i
        if x[0] == 0:
            stops[i] = x[-1]
    return starts + stops


def run_tables(data, last_mark):
    assert 0 <= last_mark <= 64 and data and all(len(row) == 73 for row in data)
    with TemporaryDirectory() as folder:
        exe = str(Path(folder) / "spanrun")
        run(
            [
                "c++",
                "-O3",
                "-std=c++17",
                str(Path(__file__).with_name("spanrun.cpp")),
                "-o",
                exe,
            ],
            check=True,
        )
        output = run(
            [exe],
            input=f"{len(data)} {last_mark} "
            + " ".join(str(x) for v in data for x in v),
            check=True,
            text=True,
            capture_output=True,
        ).stdout
    a = [list(map(int, line.split())) for line in output.splitlines()]
    assert len(a) == len(data) * 31
    assert all(len(row) == (127 if i % 31 == 30 else 65) for i, row in enumerate(a))
    return a


def compute():
    data = [
        geometry(row, b, reverse)
        for row in range(23, 29)
        for b in range(4)
        for reverse in (0, 1)
    ]
    a = run_tables(data, 13)
    assert len(a) == 48 * 31
    extra = a[30::31]
    del a[30::31]
    assert all(len(row) == 65 for row in a)
    assert all(len(row) == 127 for row in extra)
    for j in range(24):
        for i in range(127):
            if min(extra[2 * j][i], extra[2 * j + 1][i]) >= 10:
                assert 2 * (i + 1) == 16
        b = j % 4
        starts = geometry(23 + j // 4, b, b == 0)[:64]
        assert all(x.bit_count() <= 1 for x in starts)

        def inside(c):
            return c < 4 or c >= 60 or 28 <= c < 36

        assert (
            sum((x & 273).bit_count() for i, x in enumerate(starts) if inside(i)) <= 6
        )
        assert all(sum(not inside(i) for i in range(j, j + 11)) >= 3 for j in range(54))
    return a


def upper(data, kind, t, z):
    return max(
        d
        for j in range(24)
        for d in range(65)
        if d
        <= t + z + min(data[60 * j + 30 * rev + 10 * kind + t][d] for rev in range(2))
    )


data = compute()

for kind in (1, 2):
    maxima = []
    for t in range(1, 9):
        maxima.append(upper(data, kind, t, 0))
    print(kind, maxima)
    if kind == 1:
        assert all(v < 8 * t for t, v in enumerate(maxima, 1))
    else:
        assert maxima[1] == 13
        for t in range(1, 9):
            for u in range(t, 9):
                ma, mb = maxima[t - 1], maxima[u - 1]
                if ma + mb < 8 * (t + u - 1):
                    continue

                def native(rank, maximum):
                    return max(
                        min(data[60 * j + 30 * r + 20 + rank][d] for r in range(2))
                        for j in range(24)
                        for d in range(maximum + 1)
                    )

                k = min(native(t, ma), native(u, mb))
                if 2 * k + t + u < 8 * (t + u - 1):
                    continue
                assert t == u == 2
assert 48 * 2 * 512 * 64 * 9 < 2**25
