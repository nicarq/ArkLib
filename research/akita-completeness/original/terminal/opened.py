import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import P, cos_range

from terminal import F, density, p

assert __debug__


def check():
    a = [1] * 16 + [2] * 48 + [1] * 16
    m2 = sum(
        b * c * cos_range(4 * (i - j))[1]
        for i, b in enumerate(a)
        for j, c in enumerate(a)
    )
    assert F(m2, 4 * P) < 57**2
    d2 = 6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2
    t = F(21, 4) / 10**6 / d2
    k = (
        2
        * t
        * F("1.05")
        * (4 + F("1.05") + 4 * F(".625") + F(".53") - 2 * F(".625") * 17 / 256)
    )
    l = 25 * k * 57 * 170
    assert l < 3
    assert 2 * 32**2 < p
    b = F(9, p**4)
    delta = F(99 * 60, p)
    assert l * (delta + 60 * p * b) < F(".000005")
    assert 170 * density + p * 3600 * b < F("170.00001")
    assert l * l * (delta**2 + 3600 * p**2 * b) < F("1e-9")
    groups = 25 * k * k * 57**2 * 112
    assert groups < F(".001185")
    price = 1 + F(".000005") + F(".6") * (F("170.00001") * groups + F("1e-9"))
    print(float(groups), float(price))
    assert price < F("1.121")


if __name__ == "__main__":
    check()
