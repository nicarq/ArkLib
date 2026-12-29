import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / f) for f in ("l3", "terminal")
)
from linearcombo import cov, high_table, images, s, schur
from rawlinear import B, F, a, ex, grid, logup, m2, opening, suffix, up, zprice
from renyiphase import scores
from variablephase import phases

assert __debug__


def terms(L, w, v, h, r, f, O, Z, D):
    t = a * L * L / 2
    to = t * (1 + O) / (v * v)
    to0 = t * (1 + O) / (v * (v + r * (1 + O)))
    to15 = t * (1 + O) / (v * (v + r * F(43, 64) * (1 + O)))
    tz = t * (1 + Z) / (v * (v + r * F(42, 64) * (1 + Z)))
    td = t * (1 + D) / (h * v)
    tde = t * (1 + D) / (v * (h + w * (1 + D)))
    raw = t * (1 + D) / (h * h)
    U, _, C, _, _ = scores(L)
    z = 1024 * (ex(C / w) - 1 - C / w) * U * U / (C * C * F("1.265"))
    assert z < 6
    delta = F(45, 100)
    donor = t * delta**2 * 5 * m2 / (w * (1 - z / 6))
    g = F(85, 4) * 16 * 128 * B / 1024
    assert 2 * raw * g < 1
    donor += 5 * h * raw * ((1 - delta) ** 2 * m2 + 2 * g) / (1 - 2 * raw * g)
    late = h * grid(F(10, 16) * raw)
    rem = (9 * to15 + 112 * tde + 9 * td) / 16
    assert grid(2 * rem) < 60
    early = v * (grid(rem) + suffix(F(13, 16) * td))
    opener = v * (opening((64 * to0 + 2 * to + to15) / 67, 67) + F(".25") * to)
    response = v * (1 - f) * zprice(tz / (1 - f))
    return tuple(up(x) for x in (opener, response, late, early, donor))


def branch(L, i, j, r, A, C):
    w, h, r = [F(x, 100) for x in (i, j, r)]
    v = w + h - r
    u = 1 - w - h
    assert 0 < r <= w and 0 <= u <= F(".08")
    t, K = cov(w, L)
    low = t + r * (F(".07") + F(22 * phases(K / r, 4) + 42 * phases(K / r, 5), 64))
    base = (
        s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496)
        - F("104.64")
        + F(".013")
        + schur.opening(s)
    )
    if u:
        base += u * images(2 * s / u, 7)
    total = 0
    for args, k0, k1 in [(A, 0, 24), (C, 24, 110)]:
        O, Z, D, f = [F(x, 100) for x in args]
        assert 0 < f < 1 and min(O, Z, D) > 0
        fees = terms(L, w, v, h, r, f, O, Z, D)
        a0 = high_table(v, h, f, O, Z, D, k0, k1)
        total += ex((a0 + sum(fees)) / (v * 32)) ** 32
    y = base + low + v * (logup(total) + F(".05"))
    print("terms", float(L), *[round(float(x), 5) for x in (base, low, y)], flush=True)
    return y


def strategy(L):
    return [
        (40, 60, 20, (100, 100, 100, 8), (185, 85, 135, 60)),
        (40, 54, 20, (125, 100, 85, 26), (195, 125, 165, 48)),
    ]


if __name__ == "__main__":
    for k in (150, 140, 135, 130, 125, 120, 115, 110, 105, 100, 90, 80, 50):
        L = F(k, 100)
        vals = [branch(L, *job) for job in strategy(L)]
        print("combined", k, float(sum(vals) / 2), flush=True)
        bounds = {
            50: 801,
            80: 951,
            90: 1013,
            100: 1082,
            105: 1120,
            110: 1159,
            115: 1200,
            120: 1244,
            125: 1291,
            130: 1339,
            135: 1391,
            140: 1447,
            150: 1570,
        }
        assert sum(vals) / 2 <= F(bounds[k], 100)
        assert vals[0] < F("17.63")
