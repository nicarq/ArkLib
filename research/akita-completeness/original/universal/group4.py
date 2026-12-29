import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
from shape4 import Counter, F, Q, adj, bigexp, ceil, explow, log, rate, rise, up

assert __debug__
assert F(9, 2) ** 2 / F(".2") > 100
assert (33 - F("23.65")) ** 2 / F(".2") > 120
assert F("29.934") ** 2 >= 896
assert F(101, 100) ** 2 * 18 < 32
w = 2 * F(87, 10**6) * F(".2625") * 400000000 / 42325
assert 0 < w < 1
assert (
    1024 * 224 * 27925 + F(".2625") * 224 * 160000000 * (1 + rise(w) / w)
) / 42325 <= 450000


def option(whole, d, f, J, high, ray):
    norm = 47
    lam = 24
    a, m = F(".27"), F(".2391")
    p = a / (1 + a)
    beta, T = m + F(2, 1230), F(".13")
    opt = []
    now = adj(a)
    entries = {
        6: [5048448, 5054208, 5059072, 5067520, 5078784, 5094784, 5114624],
        5: [5163520, 5188864, 5208704, 5233536, 5260800, 5289856, 5318144],
        4: [5424128, 5486720, 5517824, 5548288, 5577600, 5713792, 6604544],
    }
    for j in range(40, 121, 10):
        t, L = rate(j, whole)
        t = F(ceil(t * 10**6), 10**6)
        L -= F(603, 10**6)
        w = 2 * t * F(".283") * f
        assert w + 2 * beta * t * f < 1 and 2 * t * f <= 2
        q = (p + F(2, 1230)) * t
        b = up(
            (p * (1 - 3 * p) / 2 + (m - p) ** 2) * t**2
            + rise(w) / (2 * f * f)
            + q * F("29.934") / (2 * norm)
        )
        cost = (
            now
            + q * (F("29.934") * norm / 2 + 47 + 2 * f)
            - L
            - 324 * t
            + b * (J - F("2.8") * 1152 - 768 * F("1.4") ** 2)
        )
        s = b * F("2.8") * 224 / 10**6
        fac = 1 / (1 + 2 * beta * lam * (T - t))
        for k, mid in zip([6, 8, 9, 10, 11, 12, 13], entries[d]):
            h = s * 10**6 / k
            low = s * 10**6 / {4: 30, 5: 37, 6: 45}[d]
            hv = F(".07")
            rem = 1 - h - low - hv
            if rem < F(".15" if ray else "0"):
                continue
            assert s / hv <= F(87, 10**6)
            c = cost + s * (mid + high + {4: 4966093, 5: 4974143, 6: 4983344}[d])
            opt.append((c, 1 - 2 * beta * T * lam * fac, 2 * beta * T * fac**2, rem))
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-15, 16)
        for j in range(-15, 16)
        if 2 * (i * i + j * j) <= 420
    )
    total = 0
    for r, count in radii.items():
        best = 100
        for cost, slope, z, h in opt:
            theta = r * z
            v = cost - r * slope
            candidates = [
                F(ceil(10000 * x), 10000)
                for x in (
                    (v - 2 * theta, v - F(".35") * theta + F(".05") * theta**2 / h)
                    if ray
                    else (v,)
                )
            ]
            if max(candidates) >= 0:
                continue
            best = min(best, sum(F(Q, explow(-x)) for x in candidates))
        assert best < 1
        total += count * best
    total *= F(200, 314) * F(bigexp(F(".031")), Q)
    law = F("1.01") ** 2
    total = (
        law * (total + 41 * F(Q, explow(120)))
        + 41 * 64 * F(Q, explow(F(".26") * 420))
        + F(Q, explow(94))
    )
    print(whole, d, f, J, high, ray, log(float(total)), flush=True)
    assert total * bigexp(F(92)) < Q


if __name__ == "__main__":
    for whole in (1, 2):
        for d, J in [(6, 765), (5, 660), (4, 460)]:
            option(whole, d, 5, J, 450000, 2)
        for d, J in [(6, 825), (5, 735), (4, 600)]:
            option(whole, d, 5, J, 450000, 0)
