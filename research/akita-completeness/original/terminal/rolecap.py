from functools import cache
from itertools import combinations, product

from leafplane import D
from principal import F, norm2

assert __debug__


@cache
def constants():
    g = F("3.5") * F(".625") * F("7.8315625") / (10**6 * F("7.72715"))
    lo, hi = norm2()
    a = 1024 * g * lo
    v = 1 / (1 - 2 * F(".091") * F("21.25") * D * 8 / 10**6)
    b = F("7.73249"), F("7.73250")
    assert b[0] <= a * 273 / 256 <= 1024 * g * hi * 273 / 256 <= b[1]
    assert v > 0 and F("1.75") * hi * 342 * v / (10**6 * a * a) < F(".0404")
    return b


def det(p, q, r):
    a, b, c = p[:3]
    d, e, f = q[:3]
    h, i, j = r[:3]
    return a * (e * j - f * i) - b * (d * j - f * h) + c * (d * i - e * h)


def vertices(faces):
    for t in combinations(faces, 3):
        d = det(*t)
        if not d:
            continue
        x, y, z = (
            F(det(*(v[:k] + v[3:] + v[k + 1 : 3] for v in t)), d) for k in range(3)
        )
        if all(a * x + b * y + c * z <= w for a, b, c, w in faces):
            yield x, y, z


def faces(lo, hi, U, V=0):
    b = [(-1, 0, 0, -lo), (1, 0, 0, hi)]
    for s, p, q in product((2, -2), (F("3.2"), F("-3.2")), (F("3.2"), F("-3.2"))):
        b.extend([(s - V, p - s, q - s, U), (s, p - s, q - s, 85)])
    return tuple(b)


def peak(data):
    return max(
        F(".0404") * ((b - x + F(3, 2) * (low + m)) ** 2 + F(3, 4) * (low - m) ** 2)
        for x, y, z in vertices(data)
        for b in constants()
        for low, m in [(256 * y / 255, 16 * z / 15)]
    )


limits = [
    (0, 8, "7.10"),
    (8, 12, "6.52"),
    (12, 16, "5.58"),
    (16, 20, "10.48"),
    (20, 22, "13.51"),
    (22, 26, "20.73"),
    (26, 30, "29.49"),
    (30, F(145, 4), "42.52"),
]
if __name__ == "__main__":
    for lo, hi, t in limits:
        z = peak(faces(lo, hi, 6, F("2.3")))
        assert z < F(t)
        print(lo, hi, float(z))
    z = peak(faces(-F(145, 4), F(145, 4), 85))
    assert z < F("92.62")
    print(float(z))
