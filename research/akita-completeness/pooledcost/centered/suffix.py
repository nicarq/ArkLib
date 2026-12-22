from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from math import ceil

from cubic import compare
from cubic import report as previous
from geometry import Q, g

from reference import bill, d, earlier, profile


def layout():
    rows = {}
    for r in range(110):
        seen = {}
        for j in range(192, 214):
            i, u = divmod(256 * r + j - 16768, 11)
            if 0 <= i < 1024:
                seen.setdefault(i, []).append((j, u))
        if seen:
            rows[r] = seen
    assert sorted(rows) == list(range(65, 109))
    touched = {}
    for r, row in rows.items():
        assert sum(map(len, row.values())) == 22
        assert sum(j <= 212 for pairs in row.values() for j, u in pairs) == 21
        for i, pairs in row.items():
            assert i not in touched
            layers = {8 * u + k for j, u in pairs for k in range(8)}
            groups = {t // 11 for t in layers}
            assert len(groups) == g(len(pairs))
            assert max(groups) - min(groups) + 1 == len(groups)
            touched[i] = (r, groups)
    reverse = {}
    for i in range(1024):
        for n in range(8):
            for k in range(11):
                r, j = divmod(16768 + 11 * i + (11 * n + k) // 8, 256)
                if any((3 * j + d) // 64 == 9 for d in range(3)):
                    rr, ns = reverse.setdefault(i, (r, set()))
                    assert r == rr
                    ns.add(n)
    assert touched == reverse and len(touched) == 128
    return touched


def chain():
    cursor = (256 + 2048) * 11 + 9 * 256 * 11
    assert cursor == 50688
    cursor += 8 * 256 * 32 + 256 * 32 + 2 * 128 * 11
    assert cursor == 127232
    start = (192 - 128) * 2048
    y = cursor + 128 * 32 - start
    cursor += 2 * 128 * 32 + 2 * 64 * 11
    assert cursor == 57546368 - 28032 * 2048 and cursor - start == 5760
    assert y == 256
    assert 256 * 32 == 4 * 2048 and 128 * 32 == 2 * 2048
    return y + 63 * 32


def cap(atom, offset):
    return F(2**offset) * (F(1, 2 ** (20 * 129)) + F(2, 2**atom))


def transfer():
    slots, w = profile()
    with redirect_stdout(StringIO()):
        prev = previous()
    keys = [k for k in slots if k[0] == 9]
    assert len(keys) == 10
    savings = []
    for key in keys:
        ((i,),) = slots[key]
        standard, _ = bill("res", w[key], (i,))
        ref, _fee, norm, _, _ = compare(w[key], i)
        assert earlier * (standard + w[key] * 2**75 * F(1, 2**98)) <= d * standard
        savings.append(d * standard - earlier * (ref + w[key] * norm * F(1, 2**98)))
    assert min(savings) > 0
    for k in (1, 3, 5, 6, 10):
        cost = prev - sum(sorted(savings)[:k])
        print(
            "new comparisons",
            k,
            "reference ppb",
            ceil(cost * 10**9),
            "remaining",
            4000000 - ceil(cost * 10**9),
        )


def report():
    touched = layout()
    offset = chain()
    assert offset == 2272
    N = 21 * 2048
    assert N == 43008
    bound = sum(
        256 * len(groups) + 64 * (len(groups) < 8) for r, groups in touched.values()
    )
    assert bound == 195072
    assert (Q + 99) ** (3 * 2048) < 2 * Q ** (3 * 2048)
    assert 110 * 31 * 4 < Q // 2
    print(
        "S1 rows 44, local products",
        len(touched),
        "D+ cap",
        bound,
        "offset bits",
        offset,
    )
    for num in range(1, 7):
        w = (bound + 2 * 2048) // (11 - num) + 2 * 256
        missing = (N - w - 2470) // 32
        margin = N - w - 32 * missing
        assert cap(margin, offset) <= F(1, 2**196)
        assert cap(margin - 32, offset) > F(1, 2**196)
        print(
            "selected",
            num,
            "width",
            w,
            "per row defect",
            missing,
            "total defect below",
            25 * (missing + 1),
        )
    assert cap(2471, offset) < F(1, 2**196)
    costs = []
    for a in range(10):
        w = 2 * 256 + 2 * 2048 * (a == 0)
        for i, (r, groups) in touched.items():
            if i >= 4 and i // 64 == a:
                w += 256 * len(groups) + 64 * (len(groups) < 8)
        costs.append(w)
    print("identity row widths", costs)
    assert max(costs) == 17984 and cap(N - max(costs), offset) < F(1, 2**306)
    transfer()


if __name__ == "__main__":
    report()
