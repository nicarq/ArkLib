from fractions import Fraction as F
from functools import cache
from pathlib import Path
from os import environ
from json import dumps

from charge import ETA4, J4, N, carried, full, quote as quote, sites, upper_root
from shifts import Local, response, t


SHAPES = sorted({full.shape(v) for v in range(512)})


@cache
def high(p, dense):
    p = min(p, F(1, 8))
    unit = sites(p) if dense else full.cells(p, False)
    return high_shape(unit, dense, 8)


def high_shape(unit, dense, low):
    candidates = []
    for shape in SHAPES:
        counts = list(shape)
        counts[6] += 26
        if dense:
            counts[5] -= 1
            counts[8] += 1
        else:
            counts[8] += counts[1] + counts[5]
            counts[1] = counts[5] = 0
        assert sum(counts) == 60 and min(counts) >= 0
        assert counts[0] == 8 and counts[2] == 8
        assert 0 <= low <= 8
        counts[8] += 8 - low
        counts[0] = low
        candidates.append(
            tuple(
                sum(k * a[i] for k, a in zip(counts, unit, strict=True)) for i in (0, 1)
            )
        )
    u, r = map(max, zip(*candidates, strict=True))
    assert u <= 60 * 14336 and r <= 60 * 103000
    return carried.ORIGIN + carried.SLOPE * u, carried.SCALE * r


def moment(p, case, opening):
    r, y, x = response(case, p)
    h, a = high(p, case.joint_low)
    mu = r[1] + carried.LOW * (16 * y[1] + x[1])
    v, w = r[2], r[4]
    if opening:
        mu += F(1, 1000)
        v += F(2, 1000) * upper_root(r[2], 2) + N
        w += (
            F(4, 1000) * upper_root(r[4] ** 3, 4)
            + 6 * N * r[2]
            + 4 * 4300000 * r[1]
            + 3 * N**2
        )

    def carry(k):
        return carried.LOW * (16 * upper_root(y[k], k) + upper_root(x[k], k))

    second = upper_root(v, 2) + F(98015, 100000) * a + F(184961, 100000) + carry(2)
    fourth = upper_root(w, 4) + ETA4 * a + J4 + carry(4)
    return tuple(
        min(cap, t.up(value))
        for value, cap in zip((mu, second, fourth, h), CAPS, strict=True)
    )


CAPS = (51000, 51000, 51000, 1108)
CASES = tuple(Local(l, joint) for joint in (True, False) for l in (5, 4))
ROOT = Path(environ["TMPDIR"])


def main():
    assert __debug__ and carried.ORIGIN + carried.SLOPE * 60 * 14336 <= CAPS[3]
    assert 38080 + ETA4 * carried.SCALE * 60 * 103000 + J4 + 9520 + 85 * F(
        19040, 4096
    ) < min(CAPS[:3])
    rows = []
    for case in CASES:
        for opening in [True, False] if case.joint_low else [False]:
            vals = [moment(p, case, opening) for p in t.GRIDP]
            lists = [
                t.tops(col, cap)
                for col, cap in zip(zip(*vals, strict=True), CAPS, strict=True)
            ]
            assert all(sum(m for _, m in row) == 1 for row in lists)
            print(
                "late, joint, opening, mass-one event means",
                case.late,
                int(case.joint_low),
                int(opening),
                *(str(x) for x in vals[0]),
                flush=True,
            )
            rows.append(
                [
                    case.late,
                    case.joint_low,
                    opening,
                    [[int(z * t.SCALE) for z in row] for row in vals],
                ]
            )
    (ROOT / "priced.json").write_text(dumps(rows) + "\n")


if __name__ == "__main__":
    main()
