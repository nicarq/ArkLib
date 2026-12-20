"""Per-band diagnosis of the generalized present charge: python3 -B diag.py DATADIR NAME..."""
import json, sys
from pathlib import Path
from price import allowance, debit, ppm
from cert import column_options, second_width

BANDS = ((0, 80), (80, 240), (240, 272), (272, 512))
for name in sys.argv[2:]:
    cols = json.loads((Path(sys.argv[1])/(name+".json")).read_text())
    print(name)
    for lo, hi in BANDS:
        rows = []
        for c in cols[lo:hi]:
            split, nosplit = column_options(c)
            base = allowance(c["j"])
            ds, dn = debit(split[0], base, *split[1:]), debit(nosplit[0], base, *nosplit[1:])
            rows.append((split[0], c["w"], split[1]-nosplit[1], c["v"], c["opening_c"], c["opening_n"], ds, dn, min(ds, dn)))
        n = len(rows)
        m = lambda k: sum(r[k] for r in rows)/n
        mx = lambda k: max(r[k] for r in rows)
        print(f"  {lo:3d}-{hi-1:3d} centre {m(0):8.0f} max {mx(0):6d} | w {m(1):6.0f} max {mx(1):5d} | B width {m(2):5.0f} | v {m(3):7.0f} max {mx(3):6d} | open c {m(4):6.0f} max {mx(4):6d} n {m(5):6.0f}"
              f" | split {ppm(sum(r[6] for r in rows)):10.1f} nosplit {ppm(sum(r[7] for r in rows)):10.1f} best {ppm(sum(r[8] for r in rows)):10.1f} ppm of total")
