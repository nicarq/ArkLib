from ncjoint import D, ceil, dist, exp, price, run, w
from nfixedcp import allprice, caps, geometry, groups, single


def calc():
    knots = (11500, *range(12000, 26000, 1000))
    u = {}
    for n in knots:
        u[n] = allprice([single(n, k, 2) for k in groups], groups)
        print("cap", n, u[n], flush=True)
        caps.cache_clear()
    rows = {}
    for n in knots:
        rows[n] = [[ceil(D(2**160) * x) for x in single(n, k, 2, True)] for k in groups]
        caps.cache_clear()
    cs = [sum(w(t) for t in range(512) if geometry(t) == k) for k in groups]
    costs = run(rows, 11500, counts=cs)
    slopes = (0, 300, 400, 500, 600, 700, 800, 900, 1000)
    print("powers", *slopes, flush=True)
    for a, b in zip(u, list(u)[1:] + [26000]):
        p = exp(-D(".6931471805599453") * D(str(u[a])))
        z = dist(costs, 11500, b, p)
        print(a, b, *[price(z, s) for s in slopes], flush=True)


if __name__ == "__main__":
    calc()
