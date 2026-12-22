from pathlib import Path
from quarter import BANDS, KNOTS, PPM, up
from fractions import Fraction as Q
from math import ceil
import json


def windows():
    knots = KNOTS[:]
    rows = [
        list(map(int, t.split()))
        for t in Path("profile-mu.log").read_text().splitlines()
    ]
    assert Q(1) + Q(1, 10**12) > Q(10**18 + 1, 10**18) ** 30
    for i, n in enumerate([18000, 16000, 14500]):
        for k in (0, 1):
            assert rows[2 * i + k][:3] == [4 * i, k, (14140, 32)[k]]
        x, y = rows[2 * i][3], rows[2 * i + 1][3]
        assert x <= y and n >= 14000
        v = 2 * (Q(246 * n + 120 * 7680, 1000) + Q(2427, 8)) / 256
        assert v <= Q(x, 10**14)
        loss = Q(n + 15360, 56 * n)
        a = Q(x + (y - x) * loss, 10**14) + Q(1, 10**9)
        knots[i] = min(knots[i], ceil(a * 10**6))
    for n in [16000, 22000, 28000, 32000]:
        for line in Path(f"range{n}.exact").read_text().splitlines():
            t, budget, err, a, b, c, d, price, prev, bound, old, *_ = map(
                int, line.split()
            )
            assert t % 4 == 0 and old == KNOTS[t // 4] and bound == max(price, prev)
            knots[t // 4] = min(knots[t // 4], bound)
    print("original", KNOTS)
    print("unrestricted", knots)
    out = []
    for u, h, w in BANDS:
        if u >= 54000:
            out.append([u, 430081, [224 * x for x in knots]])
            break
        out.append([u, h, [min(a, 224 * b) for a, b in zip(w, knots)]])
    assert out[-1][0] == 54000 and all(
        out[i - 1][1] == r[0] for i, r in enumerate(out) if i
    )
    for i, b in enumerate(knots):
        print(
            4 * i, KNOTS[i], b, "reduction permille", (KNOTS[i] - b) * 1000 // KNOTS[i]
        )
    return out


if __name__ == "__main__":
    with open("bands.json", "w") as f:
        json.dump(windows(), f)
