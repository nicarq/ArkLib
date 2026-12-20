"""One-column L3 charge D_2 of directl3/marginal.md at prefixes built by run.sh.

Run in the WORK directory of run.sh: python3 -B charge.py NAME...

Per column j three upper bounds on the raw expected excess are computed.
* moment: directl3/direct.py `certificates` and marginal.py `debit`, except
  that a failed certificate input is recorded instead of asserted. A column
  with a failed input gets the full price 512-a_j.
* deterministic: the top-31 bound of blockcover/budget.md, charge
  (C(E_hat_j)/U-a_j)_+ with C rounded up to the 50-energy price grid.
* combined: the smaller of the two, as marginal.md permits.
The mean over columns is reported in ppm of the price unit. Limits are 1,492
(initial law) and 1,498 (D_2 after L1).
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys

ARCHIVE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ARCHIVE/"directl3"), str(ARCHIVE/"score")]
from marginal import LEVELS, N, UNIT, allowance, debit  # noqa: E402
from direct import ceiling  # noqa: E402
from cubic import bounds  # noqa: E402

BANDS = ((0, 80), (80, 240), (240, 272), (272, 512))


def records(path):
    values = [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()]
    assert [v[0] for v in values] == list(range(512))
    return values


def band(j):
    return (j >= 80)+(j >= 240)+(j >= 272)


def top31(name):
    raw = memoryview(Path(name+".source").read_bytes()).cast("b")
    assert len(raw) == 30*1024*128
    v = [0]*1024
    for b in range(30):
        for r in range(1024):
            start = (1024*b+r)*128
            v[r] += sum(sorted((abs(x) for x in raw[start:start+128]), reverse=True)[:31])
    return v


def digit_caps(v):
    caps = []
    for _ in range(3):
        caps.append(min(8, v))
        v = (v+8)//16
    return caps


def deterministic(j, v, cells):
    y = 0
    for i in range(3):
        r = 171*(j-i) % 512
        y += 224*(digit_caps(v[r])[i]**2+digit_caps(v[r+512])[i]**2)
    e = y+14336*(j < 240)+224*(80 <= j < 272)
    e += sum(max(x, 4816) for x in cells[(j-3312) % 512::512])
    price = LEVELS[min(len(LEVELS)-1, -(-e//50))]
    return e, max(0, price-allowance(j))


def evaluate(name):
    cells = [int(x) for x in Path(name+".images").read_text().splitlines()]
    assert len(cells) == 2400
    try:
        rows = list(bounds(name))
    except AssertionError:
        rows = None
        print(name, "score/cubic.py bounds failed; the moment certificate is unavailable")
    second = records(name+".second")
    parity = records(name+".min")
    v = top31(name)
    fails = Counter()
    totals = Counter()
    failed = 0
    per_band = [[] for _ in BANDS]
    for j in range(512):
        low = 171*j % 512
        middle = 171*(j-1) % 512
        _, p, t, minimum = second[middle]
        column = sum(cells[(j-3312) % 512::512])
        full = N*UNIT-allowance(j)
        if rows is None:
            u = w = width = center = -1
            bad = ["bounds"]
            vv = -1
        else:
            _, u, vv, w = rows[j]
            center = u-224+column
            width = w+180+19
            checks = {
                "parity": min(parity[low][1:]) >= 500,
                "second-min": minimum >= 0,
                "second-pairs": 0 <= p <= UNIT//1000,
                "second-matched": 0 <= t <= 16*UNIT,
                "moment": vv <= 31617,
                "width": width <= (1419 if j < 240 else 1299),
                "center": center <= 54000,
            }
            bad = [k for k, ok in checks.items() if not ok]
        fails.update(bad)
        failed += bool(bad)
        moment = full if bad else debit(ceiling(center), allowance(j), width)[0]
        e_hat, fixed = deterministic(j, v, cells)
        totals["moment"] += moment
        totals["deterministic"] += fixed
        totals["combined"] += min(moment, fixed)
        per_band[band(j)].append((u, column, center, width, min(parity[low][1:]), p, t, vv, e_hat,
                                  min(moment, fixed)))
    ppm = {k: float(F(totals[k], N*UNIT))*1e6 for k in ("moment", "deterministic", "combined")}
    print(f"{name} charge_ppm moment {ppm['moment']:.1f} deterministic {ppm['deterministic']:.1f} "
          f"combined {ppm['combined']:.1f} | moment-failed columns {failed} "
          f"failures {dict(fails) or 'none'}")
    for (lo, hi), data in zip(BANDS, per_band):
        u, col, cen, wid, par, p, t, vv, e_hat, d = zip(*data)
        print(f"  band {lo:3d}-{hi-1:3d} u mean {sum(u)/len(u):8.1f} max {max(u):6d} | images mean "
              f"{sum(col)/len(col):7.1f} max {max(col):6d} | center max {max(cen):6d} | width "
              f"mean {sum(wid)/len(wid):7.1f} max {max(wid):5d} | parity min {min(par):5d} | "
              f"second p max {max(p)} t max {max(t)} | v max {max(vv)} | E_hat mean "
              f"{sum(e_hat)/len(e_hat):8.1f} max {max(e_hat):6d} | combined ppb of total "
              f"{sum(d)/N:.0f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for name in sys.argv[1:]:
        evaluate(name)
