import sys
from fractions import Fraction as Q
from pathlib import Path

from drawrange import EACH
from highpair import FEE, records
from open8 import GROUP
from ordinary174 import FIXED, RESP
from positions import extrema as positions_extrema
from positions import score
from rawface import eta
from rawsix import C as RAW
from sorttile import LATE, verify_charge
from tier174 import extrema, fee
from vectorprice import amount, cut

assert __debug__
late = set(LATE.values())


def erase_late(e, group, tile, mask, openings):
    fixed = tuple(8 if i in late else a for i, a in zip(group, mask, strict=True))
    return amount(e, group, tile, fixed, openings)


def w150(e, high, openings):
    assert len(high) == 512
    e = e.copy()
    e[2:1536:3] = high
    e[1538:3072:3] = [0] * 512
    return score(e, openings, set(), late) + (FEE - fee) / 512


def verify():
    verify_charge()
    assert cut(64, 166)[0] == 710
    assert late == {10 * r + b for r in range(23, 29) for b in range(4)}
    assert not late & FIXED
    a = Q(76, 2**150) + 2 * 8 * 12 * 256 * eta**64 / 2**166
    a += Q(512, 2**160) + Q(1, 2**149)
    assert a * 2**136 < Q(4838, 10**6)
    a += 160 * (Q(1, 2**170) + 256 * eta**64 / 2**166)
    a += 320 * (1 + 256 * eta**32) / 2**178
    assert a * 2**136 < Q(5, 1000)
    print("auxiliary upper including eligible response comparisons", float(a * 2**136))
    e = [700 + (i * 773) % 5700 for i in range(5904)]
    op = {i: GROUP for i in range(30)}
    high = [e[2 + 3 * i] + e[1538 + 3 * i] for i in range(512)]
    for m, n, count in ((0, 0, 150), (3, 4, 182), (8, 10, 230), (10, 10, 230)):
        primary = {10 * r + b for r in RESP for b in range(m)}
        extra = {10 * r + b for r in RESP for b in range(m, n)} | late
        hidden = FIXED | primary | extra
        assert len(hidden) == count
        assert all(10 * r + b in hidden for r in range(16, 29) for b in range(10))
        t = e.copy()
        for i in hidden:
            t[3312 + 8 * i : 3320 + 8 * i] = [0] * 8
        t[3072:3312] = [0] * 240
        if not m:
            t[2:3072:3] = [0] * 1024
            assert w150(t, high, op) == w150(e, high, op)
        else:
            v = score(e, op, primary, extra)
            assert v == score(t, op, primary, extra)
            if m == 3:
                lo, hi = extrema(e, op, EACH, erase_late)
            else:
                lo, hi = positions_extrema(e, op, m, False, erase_late)
            assert lo <= v <= hi
        print("deleted", count, "retained", 300 - count, "primary per response row", m)


def report(rows):
    data = []
    for _, e, high, op in rows:
        data.append(
            (
                *extrema(e, op, EACH, erase_late),
                w150(e, high, op),
                *positions_extrema(e, op, 8, False, erase_late),
            )
        )
    for label, vs in zip(
        ("V182 min", "V182 max", "W150", "A230 min", "A230 max"),
        zip(*data, strict=True),
        strict=True,
    ):
        print(label, len(vs), float(max(vs)), sum(v <= Q(39, 40) for v in vs))


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        report(
            records(
                *(Path(p).resolve() for p in sys.argv[1:4]),
                map(Path, sys.argv[4:]),
                raw=RAW,
            )
        )
