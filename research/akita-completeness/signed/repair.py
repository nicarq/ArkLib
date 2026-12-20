import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "middlecost"))
from full_control import Q, rank

if not __debug__:
    raise RuntimeError("Use assertions.")


def sign(i):
    assert 0 <= i < 1024
    return 1 if (i**3 + i) % 1031 < 516 else -1


def shifts(r):
    return tuple(32 * ((4 * r + l) % 64) + l for l in range(4))


def repair():
    active = [43 * r + 1 for r in range(60)]
    restores = {}
    for r, c in enumerate(active):
        if c < 640:
            s = r + (48 if r < 12 else 32)
            h = active[s]
            assert h >= 1408 and h not in restores.values()
            assert shifts(s) == shifts(r)
            restores[c] = h
    assert len(restores) == 15
    clean = [
        j
        for j in range(59, 128)
        if not set(active).intersection(range(11 * j, 11 * (j + 1)))
    ]
    assert min(clean) * 11 >= 640 and max(clean) * 11 + 11 <= 1408
    bs = [[1] * len(clean)] + [[sign(j + 128 * k) for j in clean] for k in range(8)]
    rs = [rank(bs + [[sign(8 * j + g) for j in clean]]) for g in range(8)]
    assert len(clean) == 52 and rs == [10] * 8
    print("root matches, free corrections, ranks", len(restores), len(clean), *rs)
    return set(clean)


def windows():
    first = [b * 1024 + 512 for b in range(16)]
    low = [s + (-s % 48) for s in first[:12]]
    assert all(s <= c < s + 512 and c % 48 == 0 for s, c in zip(first, low))
    assert min(low) >= 0 and max(c // 48 for c in low) < 256
    print("low cell offsets", *(c % 1024 for c in low))
    e = [divmod(c - 12288, 32) for c in first[12:15]]
    assert e == [(r, 0) for r in [16, 48, 80]]
    assert 15808 + 128 >= first[15] and 15808 + 256 <= 16384
    assert all(6 + 2 * r + 5 < 32 for r in range(5))
    print("E1 rows, first full interior T1 subrow", *(r for r, _ in e), 1)
    starts = []
    for block in range(16, 29):
        j = 1024 * block - 15808
        lo, half = divmod(j, 128)
        hi, last = divmod(j + 1023, 128)
        assert lo >= 0 and hi == lo + 8 <= 108 and (half, last) == (64, 63)
        assert lo == 8 * block - 124
        starts.append(lo)
    print("window starts", *starts)


def prices():
    d = F(1003291, 1000000)
    rho = F(2**32, Q) ** 2048
    unit = F(1, 2)
    early = 12 * (unit**512 + rho * unit**390)
    e1 = 3 * F(12, Q**4)
    t1 = F(1, Q**2048)
    windows = F(13 * (33**2) ** 16384, Q ** (16384 - 1280))
    for name, p, bits in [
        ("twelve low probes", early, 386),
        ("three E1 probes", e1, 122),
        ("T1 row 1", t1, 65000),
        ("thirteen window tests", windows, 317000),
    ]:
        assert p * d < unit**bits
        print(name, "selected below 2^-" + str(bits))
    assert d * (early + e1 + t1 + windows) < unit**122


if __name__ == "__main__":
    repair()
    windows()
    prices()
