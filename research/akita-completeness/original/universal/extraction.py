from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
D = 2048
rho = F(2**32, q)
h2 = F(38277, 1000)
cost = F(8, 7)


def level0():
    assert q % 8 == 5 and pow(q, 1024, 4096) == 1 and pow(q, 512, 4096) != 1
    assert q % 4096 not in (0, 1)
    assert 2 * 1024 * D * 99 < 2**32
    assert 8**10 == 2**30

    def collision(n):
        return F(sum((n - abs(i)) ** 2 for i in range(1 - n, n)), n**4)

    p = rho**4 * collision(8) ** 10 * collision(4)
    assert p**1000 * 2**38277 < 1
    assert all(n**n * 7 ** (2 * n - 2) < q * q for n in range(2, 9))
    assert all(t + 1 <= cost * t for t in range(7, 12))
    assert 31 * 110 * 4 < 2**14


def outer(delta):
    c = 1024 - 84 * delta
    assert c > 0
    rmax = max(r for r in range(1, 257) if c * r - 2558 < 144 * r + 80)
    tmax = 0
    for n in range(1, rmax + 1):
        slope = 144 * n + 79
        assert slope < c
        t = (2558 - slope * (n - 1)) // (c - slope)
        tmax = max(tmax, t)
    assert tmax <= 5
    assert all(c * r - 2558 >= 144 * r + 80 for r in range(rmax + 1, 257))
    assert q - 1 > 2**31
    assert (
        255 * 2 * 2 * F(1, 2**160)
        + 2 * F(1, 2 ** (2 * (256 * c - 2558) - 32 * 8 * 511))
    ) / (q - 1) < F(1, 2**181)
    return rmax, tmax


def words(t):
    s = max(0, (256 * t - 16768) * 8)
    e = min(8 * 11264, (256 * (t + 1) - 16768) * 8)
    return e // 11 - (s + 10) // 11


def pair(j):
    cell = [512 * i + j for i in range(60)]
    z = [x for x in cell if x < 12288]
    assert len(z) == 24 and sorted((x // 16) % 3 for x in z) == sorted(
        list(range(3)) * 8
    )
    o = [(x - 12288) // 32 for x in cell if 12288 <= x < 15808]
    a = [(x - 15808) // 128 for x in cell if 15808 <= x < 29888]
    assert len(set(a)) == len(a)
    assert len(set(o)) == len(o)
    fixed = [t for t in a if t < 65]
    full = [t for t in a if 66 <= t < 109]
    edge = [t for t in a if t in (65, 109)]
    assert len(full) in (10, 11)
    assert len(fixed) <= 17 and len(edge) in (0, 2)
    if edge:
        assert 64 <= j < 192 and len(fixed) == 16 and len(full) == 10
        assert not set(edge).intersection(o)
    return len(fixed), len(full), len(edge), set(o)


def exponent(k, d, delta, t):
    assert k * 256 > d + 1024 * delta
    return (
        (h2 - 32) * (k * 256 - d - 1024 * delta) - cost * (k * 256 + d + t * k * 11)
    ) / 4


def test():
    level0()
    assert min(map(words, range(66, 109))) == 185
    assert words(65) == words(109) == 93
    for delta in range(4):
        r, t = outer(delta)
        for mode in ["all", "all-open", "pair"]:
            if mode == "all" and delta > 1 or mode == "all-open" and delta > 2:
                continue
            margins = []
            for j in range(512):
                fixed, full, edge, _o = pair(j)
                d = 511 + 2047 + 510 + 126 + 128 * fixed
                base = 24 * 1024
                n = full + (edge if mode == "all" else 0)
                under = 1 if mode == "pair" else 4
                margins.append(
                    exponent(185, d, delta, t)
                    - 256 * t
                    - F(base + (n + under) * 4096, 2)
                )
                if edge and mode == "all":
                    margins.append(
                        exponent(93, d, delta, t) - 256 * t - F(base + edge * 4096, 2)
                    )
            assert min(margins) > 1100
            print(
                "missing signs",
                delta,
                "outer",
                r,
                t,
                "mode",
                mode,
                "margin",
                int(min(margins)),
            )
    assert 45 * F(1, 2**1100) < F(1, 2**1094)
    assert 2 * F(1, 2**181) + F(1, 2**1094) < F(1, 2**179)


if __name__ == "__main__":
    test()
