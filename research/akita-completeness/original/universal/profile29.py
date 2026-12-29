from itertools import product

from affinebit import limit
from high29rank import pow2

assert __debug__


def cases(bound, extra):
    for x, y in product(range(bound + 1), repeat=2):
        if x + y > bound:
            continue
        r = bound - x - y
        for d in [6556, 6646, *[192 * p - 512 + 7 for p in [x, y] if p >= 4]]:
            if d < 256:
                continue
            used = [p < 4 or d > 192 * p - 512 + 7 for p in [x, y]]
            assert any(used)
            C = [6144 * p + (limit if d >= 6557 else 2048) for p in [x, y]]
            common = min(C) if all(used) else -100000
            for i in [0, 1]:
                if not used[i]:
                    continue
                for L in range(6647):
                    cost = max(common, C[i] - 32 * L)
                    defect = max(0, (cost + 180 - 1) // 32)
                    assert defect < 2048
                    h = 1024 * sum(used) - defect
                    D = 1024 * r + d
                    gap = min(
                        32 * h - 4096 - 4 * D, 32 * h - 2048 - 4 * (D + min(d, extra))
                    )
                    if gap >= 200:
                        yield gap, (x, y, d, i, L, h, "direct")
                        break
                    assert all(used)
                    defect_other = (C[1 - i] + 179) // 32
                    assert defect_other < 1024
                    digit = min(
                        15 * (128 * a * (8 - r) - L) - 32 * defect_other - 2048 * a
                        for a in [1, 2]
                    )
                    yield digit, (x, y, d, i, L, h, "digit")
                else:
                    raise AssertionError((x, y, d, i, L, h, gap))


if __name__ == "__main__":
    for bound, extra in [(7, 0), (6, 2047), (2, 6646)]:
        outcomes = list(cases(bound, extra))
        for kind in ["direct", "digit"]:
            gap, witness = min((m, z) for m, z in outcomes if z[-1] == kind)
            assert gap >= 200
            print(bound, kind, gap, witness)
    assert 6144 - 4 * 4096 <= limit
    error = (
        pow2(-1136)
        + 2 * (pow2(-1000) + pow2(-250) + pow2(-270))
        + 5 * pow2(-178)
        + 6 * 3 * pow2(-199)
    )
    assert error < pow2(-175)
