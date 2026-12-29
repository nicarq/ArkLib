from fractions import Fraction as F
from math import comb


def optimum(law, x):
    def price(t):
        a, b = t.as_integer_ratio()
        p = d = 0
        for s, w in law:
            h = b + (s - x) * a
            if h > 0:
                p += w * h**3
                d += 3 * w * (s - x) * h**2
        m = sum(w for _, w in law)
        return F(p, b**3 * m), F(d, b**2 * m)

    l, r = F(0), F(1)
    assert price(l)[1] < 0 < price(r)[1]
    for i in range(70):
        q = (l + r) / 2
        if price(q)[1] > 0:
            r = q
        else:
            l = q
    p, d = price(l)
    assert l > F(1, x)
    return p + (r - l) * d, p


def test():
    for n, a in ((341, 6), (310, 6), (248, 7)):
        law = [((2 * i - n) * a, comb(n, i)) for i in range(n + 1)]
        for endpoints in [
            (496, 529),
            tuple(next(s for s, w in law if s >= t) for t in (496, 529)),
        ]:
            low, high = (
                sum(pair) * 65536 for pair in zip(*(optimum(law, x) for x in endpoints))
            )
            assert high - low < F(1, 10**25)
            if n == 341:
                assert low > F(105236, 100000)
            exact = F(
                65536 * sum(w for x in (496, 529) for s, w in law if s >= x), 2**n
            )
            print(
                endpoints,
                "E,V,n,a, 65536 x best cubic lower/upper at scale 10^10, exact price",
                128 * (n // 31) * a * a,
                n * a * a,
                n,
                a,
                int(low * 10**10),
                int(high * 10**10) + 1,
                float(exact),
            )


if __name__ == "__main__":
    test()
