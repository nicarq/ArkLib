from pathlib import Path
from quarter import *
import subprocess

W = 100000
A = 100000


def certificate(profile, count):
    rows = []
    for line in Path(profile + ".txt").read_text().splitlines():
        t, *values = map(int, line.split())
        m, z = values[:32], values[32:]
        assert t in range(0, 128, 4)
        assert len(m) == 32 and min(m) >= 0 and sum(m) < 30000000
        assert len(z) == count and sum(map(abs, z)) < 20000000
        rows.append([t, m, z])
    assert rows
    return rows


def proof(rows, keys):
    C0 = [round(Q(v * A, R)) for v in C]
    assert all(abs(v * R - w * A) + A <= R for v, w in zip(C0, C))
    lines = [C0, [len(keys)], *keys]
    for t, m, z in rows:
        assert len(m) == 32 and len(z) == len(keys)
        lines.append([t, *m, *z])
    return "\n".join(" ".join(map(str, v)) for v in lines) + "\n"


def run(profile, limit=0):
    keys = modes(5)
    rows = certificate(profile, len(keys))
    bins = list(ranges(limit))
    tab = list(grid(keys, bins))
    data = proof(rows, keys)
    Path(profile + ".checks").write_text(data)
    with open(profile + ".exact", "w") as f:
        p = subprocess.Popen(
            ["./exact"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )
        p.stdin.write(data)
        p.stdin.close()
        for row, text in zip(rows, p.stdout):
            t, n, e, *point = map(int, text.split())
            assert t == row[0]
            m, z = row[1:]
            opt = max(
                (
                    sum(a * b for a, b in zip(m, w))
                    + sum(i * (a if i < 0 else b) for i, (a, b) in zip(z, c)),
                    j,
                )
                for j, (c, w) in enumerate(tab)
            )
            candidate = ceil(Q((n + e) * PPM, 8 * A * W) + Q(opt[0], W))
            prev = max(
                (up(w[t // 4], 224) for a, b, w in BANDS if a < limit), default=0
            )
            price = max(prev, candidate)
            print(
                t,
                n,
                e,
                *point,
                candidate,
                prev,
                price,
                KNOTS[t // 4],
                *bins[opt[1]][:4],
                file=f,
                flush=True,
            )
            print(t, candidate, prev, price, KNOTS[t // 4], point, flush=True)
        assert p.wait() == 0
    assert len(rows) == len(Path(profile + ".exact").read_text().splitlines())


if __name__ == "__main__":
    run(sys.argv[1], int(sys.argv[2]))
