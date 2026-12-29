from math import ceil

from ncjoint import dist, exp, price, run
from nholder import D, allprice, table


def go(g, rows, radii):
    cells = {n: [[ceil(2**160 * x) for x in r] for r in z] for n, z in rows.items()}
    costs = run(cells, 11500)
    slopes = (0, 300, 400, 500, 600, 700, 800, 900, 1000)
    print("powers", g, *slopes, flush=True)
    for a, b in zip(radii, list(radii)[1:] + [26000]):
        p = exp(-D(".6931471805599453") * D(str(radii[a])))
        z = dist(costs, 11500, b, p.next_plus())
        print(a, b, *[price(z, s) for s in slopes], flush=True)


if __name__ == "__main__":
    import sys

    for g in [int(sys.argv[1])] if len(sys.argv) > 1 else (2, 4, 6):
        knots = (11500, *range(12000, 26000, 1000))
        cap = {}
        for n in knots:
            cap[n] = allprice(table(g, n))
            print("cap", g, n, cap[n], flush=True)
        rows = {}
        for n in knots:
            rows[n] = table(g, n, stop=True)
        go(g, rows, cap)
