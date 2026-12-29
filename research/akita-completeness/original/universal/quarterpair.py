from generaltrace import W as prior
from generaltrace import combined, early, schur
from halfpair import F, cache, energy, images, price, revised, s


@cache
def quarter(w):
    p = F(1, 8)
    R = {58: F(83, 100), 62: F(79, 100)}[100 * w]

    def cost(d, n, r=1):
        return revised(1024 * s * r / (w * n), d, n, p)

    return (
        F(cost(2, 256, R) + cost(3, 256, 1 / R), 4000)
        + F(cost(3, 128) + cost(3, 64) + 2 * cost(3, 256), 8000)
        + F(".013")
    )


@cache
def legacy(w):
    return prior(w, 1)


def no_exterior(groups):
    E = energy(14)
    jobs = (
        ((0, 20, 60, 28), (20, 100, 56, 40))
        if groups
        else ((0, 20, 74, 26), (20, 100, 58, 42))
    )
    total = F(0)
    fixed = s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496) - F("104.64")
    for lo, hi, x, y in jobs:
        w, h = F(x, 100), F(y, 100)
        u = 1 - w - h
        assert (u > 0 and groups) or u == groups == 0
        n = fixed + F(".01") + schur.opening(s) + w * legacy(w)
        if u:
            n += u * images(2 * s / u, groups)
        total += early.ex(n + combined(E, lo, hi, w, h, 1252000000))
    return early.logup(total)


def check():
    assert 32767 * 2 * (11 - 7) >= 6144 * 12 + 512
    assert 32767 * 2 * (22 - 7) >= 6144 * (150 + 5) + 512
    for lo, hi in [(0, 64), (64, 320), (320, 576), (576, 704), (704, 960), (960, 1024)]:
        rows = list(range(24, 29)) + ([29] if not lo else [23] if lo >= 576 else [])

        def indices(b, start=lo, stop=hi):
            return {(1024 * b + j - 15808) // 128 for j in range(start, stop)}

        assert all(
            1 <= len(indices(b)) <= 2 and indices(b) <= set(range(65, 109))
            for b in rows
        )
        assert all(
            65 not in indices(b) or (lo == 576 and indices(b) == {65}) for b in rows
        )
    v = price(7, 0, quarter)
    for N, limit in [(7, 1229), (13, 1276), (17, 1324)]:
        z = price(7, N, quarter)
        print("pair", 7, N, float(v), float(z), float((v + z) / 2), flush=True)
        assert (v + z) / 2 <= F(limit, 100)
    v, z = no_exterior(0), no_exterior(7)
    print("pair", 14, 7, float(v), float(z), float((v + z) / 2), flush=True)
    assert (v + z) / 2 <= F(1328, 100)


if __name__ == "__main__":
    check()
