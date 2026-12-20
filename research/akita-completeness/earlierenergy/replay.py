from csv import DictReader
from fractions import Fraction as F

import control
import dense_e1 as dense
import middle_grid
import old_cells as bounds

if __name__ == "__main__":
    cert = middle_grid.grid()
    assert cert == (bounds.ENERGY, bounds.PROJ)
    control.placement()
    control.low()
    control.phase()
    control.table()
    assert [dense.mass(d) for d in range(8)] == [186, 357, 406, 419, 453, 469, 482, 496]
    with open(bounds.HERE / "dense.tsv") as src:
        rows = list(DictReader(src, delimiter="\t"))
    assert len(rows) == 481
    for r in rows:
        p = F(r["p"])
        a, h = dense.bounds(p)
        assert (a, h) == (F(r["a"]), F(r["h"]))
        assert dense.cells(p)[5] == (int(r["Ulate"]), int(r["Rlate"]))
        assert a <= bounds.bounds(p)[0] and h == bounds.bounds(p)[1]
    print("Dense E1 Fourier masses and all 481 sharper bounds passed.")
    for k in (4, 6, 8):
        p = F(1, 10**k)
        a, h = bounds.bounds(p)
        print(
            "Mass",
            p,
            "a and h",
            float(a),
            float(h),
            "dense a",
            float(dense.bounds(p)[0]),
            "middle U and R",
            *bounds.middle_cell(p),
        )
