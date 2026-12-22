from fractions import Fraction as F
from math import comb, ceil


def lower_counts(a, b):
    last = 0
    prev = 0
    current = 1
    out = []
    for k in range((a + 2 * b) // 2 + 1):
        out.append(current)
        num = (a - k) * current + (2 * b - k + 1) * prev + (a + 2 * b - k + 2) * last
        successor, remainder = divmod(num, k + 1)
        assert not remainder
        last, prev, current = prev, current, successor
    assert 2 * sum(out) - (out[-1] if a % 2 == 0 else 0) == 2 ** (a + b)
    return out


def charges(a, b, unit, n, left, right):
    c = lower_counts(a, b)
    mass = 2 ** (a + b)
    T = a + 2 * b
    costs = []
    for threshold in [left, right]:
        cum = values = 0
        best = F(1)
        which = 0
        for i, w in enumerate(c):
            v = (T - 2 * i) * unit
            if v < threshold:
                bound = F(values - v * cum, (threshold - v) * mass)
                if bound < best:
                    best, which = bound, v
                elif v < threshold * 8 // 10:
                    break
            cum += w
            values += w * v
        costs.append(best)
        print("threshold", threshold, "hinge", which, "upper", float(best))
    return n * sum(costs)


def bounds():
    z = lower_counts(31744, 10240)
    const = 128 * F(sum(z[: (52224 - 1756) // 2 + 1]), 2**41984)
    l0 = charges(31744, 10240, 64, 2560 * 2048, 149797, 112348)
    l1 = charges(110 * 31, 0, 4, 256 * 2048, 2185, 1912)
    print("L0", float(l0), "constant", float(const), "L1", float(l1))
    return l0, const, l1


def frequency(p, t, n=1024):
    return sum(
        comb(n, i) * p**i * (1000 - p) ** (n - i) for i in range(t + 1, n + 1)
    ) / F(1000**n)


def overlaps():
    assert F(comb(63, 31) * comb(32, 9), 2**87) < F(167, 1000)
    assert F(comb(63, 30) * (2**87 // comb(64, 31) + 1), 2**87) < F(485, 1000)
    assert F(comb(63, 30) * (2**87 // comb(64, 31)), 2**87) > F(484, 1000)
    error = frequency(485, 580) + frequency(167, 220) + F(516, 1000) ** 1024
    assert error < F(1, 1000)
    thresholds = (1756, 1784)
    assert 1754 * 64 < 112348 <= 1756 * 64 and 1782 * 63 < 112348 <= 1784 * 63
    singles = []
    for h in thresholds:
        out = lower_counts(31744, 10240)
        singles.append(F(sum(out[: (52224 - h) // 2 + 1]), 2**41984))
        del out
    combined = [[], []]
    for parity in (0, 1):
        a, b = 580 + parity, 220
        sub = lower_counts(a, b)
        upper = lower_counts(31744 - a, 10240 - b)
        mass = 52224 - a - 2 * b
        cumulative = {}
        z = 0
        for k, w in enumerate(upper):
            z += w
            if 1700 <= mass - 2 * k <= 2900:
                cumulative[mass - 2 * k] = z
        for k, h in enumerate(thresholds):
            z = 0
            for j, w in enumerate(sub):
                v = a + 2 * b - 2 * j
                z += w * (1 if not v else 2) * cumulative[h + v]
            combined[k].append(F(z, 2**41984))
        del upper
    joint = (1 - error) * sum(min(x) for x in combined)
    loss = 64 * sum(singles) - 63 * joint
    print(
        "adjacent bad support upper",
        float(error),
        "single union",
        float(64 * sum(singles)),
        "joint saving",
        float(63 * joint),
        "constant L0 upper",
        float(loss),
    )
    return loss


def bounds_all():
    l0, prior, l1 = bounds()
    const = overlaps()
    assert const < prior
    assert l0 < F(525779, 10**9) and const < F(24117, 10**13) and l1 < F(17272, 10**14)
    q = 2**32 - 99
    assert q // 2 + 64 * sum(128**i for i in range(4)) < 9 * 128**4
    top = F(112348**2, 2 * 1024 * 71 * 8**2)
    assert top > 1300
    assert F(27, 10) ** 1300 > 2**1850
    top_loss = F(1, 2**1800)
    assert 2 * 2560 * 2048 * F(10, 27) ** 1300 < top_loss
    ordinary = F(4, 5) * l0 + top_loss
    assert ordinary < F(420623, 10**9)
    reserve = F(682, 10**14)
    assert reserve > F(5, 10**12) + F(1, 2**39) + F(5, 10**16) + F(1, 2**96)
    print("general reach before prices loss", float(ordinary + l1 + F(1, 2**96)))
    assert 1 / (1 - ordinary) / (1 - l1) < F(1000421, 10**6)
    print("transfer through L1", float(1 / (1 - ordinary) / (1 - l1)))
    levels = {}
    for p in (*range(1, 11), 12, 14, 16, 18, 20, 24, 28, 32, 36, 40):
        large = {i % p for i in range(2560)} - {i % p for i in range(4, 2560, 5)}
        assert len(large) == (4 * p // 5 if p % 5 == 0 else 0)
        levels[p] = l0 * len(large) / 2560 + top_loss + l1 + reserve
    levels.update(constant=const + l1 + reserve, ones=l1 + reserve, selected=reserve)
    assert levels[40] < F(6573, 10**9)
    assert levels["constant"] < F(2592, 10**12)
    assert levels["ones"] < F(18, 10**11)
    return levels


def caps():
    a = F(1480 * 1580**3, 1600**4)
    u = 60 * 14336
    h = F(371, 100000) * u - 90
    cap = 42622 + a * (F((4 * 14336 - 19264) ** 4, 1100**3) + h**4 / 480**3)
    c = 10**6 * (F(512 * 10**9, 7726610880) - F(3, 5))

    def excess(a, b, t, k, s):
        return a * (F(k, 1000) ** 4 + 3 * F(t, 1000) ** 4) + b * (
            F(s, 1000) ** 2 + F(t, 1000) ** 2
        )

    m = max(excess(31, 460, 1080, 1354, 756), excess(20, 405, 940, 1885, 1056))
    print("caps", ceil(cap), ceil(c + m))
    assert ceil(cap) == 1408010034 and ceil(c + m) == 65665608
    return ceil(cap), ceil(c + m)


if __name__ == "__main__":
    levels = bounds_all()
    t, p = caps()
    for key in (1, 5, 10, 20, 40, "constant", "ones", "selected"):
        d = levels[key]
        print(
            key,
            "guard upper",
            float(d),
            "T units",
            float(d * t),
            "Tprime units",
            float(d * p),
        )
