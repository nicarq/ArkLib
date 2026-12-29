from collections import Counter

from cellorigin import check, family, pieces
from nactual import geo as early
from ngradebetter import geo as held

assert __debug__


def audit(k, cells, side, repeat, pre):
    key, extra, means, binary, shift = (early if pre else held)(k, repeat, [side])
    flags, f, n, r, h, scaled, partial = key
    via = Counter()
    expect = 0
    for i, cell in enumerate(cells):
        kind, t, level, _ = cell
        group = family(cell)
        mult = repeat if i // 2 == side or 48 <= i < 58 else 1
        put = group
        if i < 24:
            if 129 <= t < 141 and (pre or level == 2):
                expect |= 1 << level
            if 129 <= t < 141 and level < 2 and not pre:
                put = "direct"
        elif 48 <= i < 58 or i == (58 if k < 192 else 47):
            assert group == "late"
            put = "mean"
        elif group == "late":
            put = "F" if side == 23 else "regular"
        elif kind == "cons":
            if pre:
                put = "partial"
            else:
                via["direct"] += 1
                via["extra"] += mult - 1
                continue
        elif kind == "D" and not pre and side == 23:
            put = "direct"
        elif i == 58 and side == 29 and group == "regular":
            put = "scaled"
        elif kind.startswith("high") and side == 29:
            put = "partial"
        if group == "endpoint":
            assert cell[1] < 65
            if cell[1] == 64:
                assert cells[i ^ 1][:2] == ("O", 80)
        via[put] += mult
    assert via["F"] == f
    assert via["regular"] <= n
    assert via["scaled"] == scaled
    assert via["partial"] == abs(partial)
    assert via["mean"] == 11 + means
    assert via["binary"] <= 2 + binary
    assert via["special"] == h
    assert via["endpoint"] == r
    assert via["extra"] == shift and via["direct"] == extra
    assert (
        via["response"]
        + sum(129 <= t < 141 and level < 2 and not pre for s, t, level, _ in cells[:24])
        == 24
    )
    assert expect == flags
    if 416 <= k < 448:
        assert cells[30][:2] == ("O", 109)
        assert cells[31][:2] == ("T", 3)
        assert cells[31][3] == 12 + 2 * ((k - 416) // 16) + (k % 2)
        assert 30 * 512 + k == 15776 + k - 416
        assert 31 * 512 + k == 15808 + 3 * 128 + 96 + k - 416


if __name__ == "__main__":
    check()
    table = list(pieces())
    for k in range(512):
        for side in (23, 29):
            for pre in (False, True):
                for R in (1, 2, 3, 4, 6, 8, 9, 10, 12, 16):
                    audit(k, table[k::512], side, R, pre)
    print(512 * 2 * 2 * 10)
