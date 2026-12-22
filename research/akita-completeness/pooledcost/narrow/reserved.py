from collections import Counter
from pathlib import Path
import os
import sys

from rank import F, ceil, W, A, C, H, LAYOUT, known, slack, coefficients, centers
from image_plane import majorant

root = Path(os.environ["R"])
here = Path.cwd()
sys.path.insert(0, str(root / "residualrank"))


def selected(part):
    return part.kind != "residual" or 23 <= part.block <= 28


def original_prices():
    os.chdir(root / "columnlaw" / "sparse")
    try:
        import response as src

        ref = src.ref
        assert (ref.COEFFICIENTS, src.C, src.H) == (coefficients, C, H)
        assert tuple(ref.plane("residual", i)[0] for i in range(4)) == centers
        assert ref.inventory() == 509958579976
        weights = ref.weights()
        assert W == sum(w for g, w in weights.items() if selected(g))
        unresolved = [g for g in weights if not selected(g)]
        assert Counter(tuple(i for (i,) in g.options) for g in unresolved) == LAYOUT
        total = 0
        for g, w in weights.items():
            if selected(g):
                density = (
                    ref.prior.DENSITY if g.kind != "residual" else src.grid.DENSITY
                )
                price = max(src.quote(g, w, u) for u in g.options)
                total += w * density * src.EARLY * price
        earlier = sum(F(1, 2**i) for i in (76, 159, 91))
        assert earlier + F(139788128, 10**15) <= F(140, 10**9)
        assert total + F(140, 10**9) <= known
        print("known weight, price before exceptions ppb", W, ceil(total * 10**9))
    finally:
        os.chdir(here)


def check():
    original_prices()
    assert 1 - 5 * W * A / (2 * C) >= 0
    print("known budget, reserve, slope, excess", known, W * A, 2 * C, slack)
    print("options", LAYOUT)
    for v in (157352, 300000, 500000):
        cuts = [majorant(b, v) for b in range(4)]
        intercept = sum(
            n * 8 * max(cuts[i][2] for i in group) for group, n in LAYOUT.items()
        )
        slope = sum(
            n * 8 * max(cuts[i][1] for i in group) for group, n in LAYOUT.items()
        )
        cost = intercept + slope * v
        mult = 1 + 5 * (slack + H * cost)
        if v == 500000:
            assert (intercept, slope, cost) == (24239882408, 297912, 173195882408)
        print(
            "variance, intercept, slope, total, multiplier ppb",
            v,
            intercept,
            slope,
            cost,
            ceil(mult * 10**9),
            cuts,
        )


if __name__ == "__main__":
    check()
