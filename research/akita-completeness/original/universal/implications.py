from fractions import Fraction as Q
from math import comb
from pathlib import Path

import orderprice as o
from certgrid import BUDGET
from sixlimits import thresholds
from threeactive import C

assert __debug__
HERE = Path(__file__).resolve().parent
L3 = Path(o.__file__).resolve().parents[1] / "l3"
UNIT = 10**9


def table(path):
    entries = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    assert [k for k, v in entries] == list(range(0, 50 * len(entries), 50))
    result = [v for k, v in entries]
    assert result == sorted(result) and result[0] == 0 and result[-1] == 512 * UNIT
    return result


T = table(HERE / "single.txt")
DIRECT = {9: table(L3 / "direct11.txt"), 10: table(L3 / "direct12.txt")}
COUNTS = {9: 432, 10: 80}
MIXED = {9: (54800, 53150), 10: (59900, 58100)}
SEPARATE = {9: (54650, 53050), 10: (59750, 57950)}


def cost(n, xy):
    t, u = xy
    assert t % 50 == u % 50 == 0
    assert DIRECT[n][u // 50] <= T[t // 50]
    return T[t // 50]


def counting():
    pairs = {n: cost(n, MIXED[n]) for n in COUNTS}
    cap = max(v[72000 // 50] for v in DIRECT.values())
    assert min(pairs.values()) == pairs[9] and cap >= max(pairs.values())
    a = 430 * pairs[9] + 80 * pairs[10] + 2 * cap
    assert a == 498871378112 and a < 512 * 975000000
    print("mixed", pairs, cap, a, Q(a, 512 * UNIT), flush=True)
    b = 0
    for n, m in COUNTS.items():
        earlier = thresholds(n)
        assert max(max(v) for v in earlier) <= 70000
        assert all(x >= y for x, y in zip(SEPARATE[n], earlier[-1], strict=True))
        unit = cost(n, SEPARATE[n])
        cap = DIRECT[n][70000 // 50]
        assert cap >= unit
        b += (m - 2) * unit + 2 * cap
    print("separate", b, Q(b, 512 * UNIT), flush=True)
    assert b == 495923753270 and b < 512 * 975000000


def base():
    for i, v in enumerate(T):
        target = max(C[min(i, len(C) - 1)], o.U[min(i, len(o.U) - 1)] - 600000000)
        assert v <= target
    assert len(T) >= len(o.U)
    fee = Q(28 * 6, 512 * 10)
    assert fee == Q(21, 640)
    for e, l, low, r in (
        (7, 5, 129203, 2158),
        (6, 5, 133983, 2125),
        (5, 5, 145032, 2053),
        (4, 5, 162447, 1944),
        (3, 5, 186806, 1800),
        (2, 5, 221845, 1610),
        (7, 4, 139784, 2087),
        (6, 4, 145032, 2053),
        (5, 4, 162447, 1944),
        (4, 4, 182838, 1823),
        (3, 4, 218206, 1629),
    ):
        d = Q(low, 10**6)

        def good(rms, d=d):
            m = Q(21200 * rms * rms, 512 * UNIT)
            gap = Q(605, 1000) + fee - d - m
            return gap >= 0 and gap * gap >= 4 * d * m

        assert good(r) and not good(r + 1)
        print(e, l, low, r)
    assert Q(992, 1000) - Q(49 + 400 + 790, 100000) == Q(97961, 100000)


def exceptional():
    rho = Q(1001, 1000)
    assert Q(2**32, 2**32 - 99) ** (128 * 20) < rho
    for z in range(64):
        i = next(i for i in range(160, 230) if (i + 30) % 64 == z)
        assert 16 <= i // 10 <= 22
        assert (3312 + 8 * i) % 512 == 8 * z
    p = rho * 512 * (Q(473, 2**BUDGET) + Q(1, 2**160)) * 2**136 + Q(
        1, 2 ** (18000 - 136)
    )
    assert p < Q(49, 100000)
    print("excluded", float(p))


def diagnostic():
    def tail(n, t):
        return Q(o.tails(n)[t + 1 - 1024], o.G)

    q = {n: max(tail(n, t), tail(n - 1, u)) for n, (t, u) in MIXED.items()}
    hi = sum(m * tail(n, 72000) for n, m in COUNTS.items())
    mixed = sum(
        comb(432, k) * comb(80, 3 - k) * q[9] ** k * q[10] ** (3 - k) for k in range(4)
    )
    assert hi * 2**217 < 1 and mixed * 2**144 < 1
    print("diagnostic exponent floors", 217, 144)


if __name__ == "__main__":
    exceptional()
    counting()
    base()
    diagnostic()
