from ratebook import *
from quarter import modes, orbit, cap, feature, C, R
from collections import Counter
from tensor import extras
from universal import universal_h
from layout import band, Layout, first
from projection import packet
from mesh import FEE
from analytic import mid, low as lowd
from hashlib import sha256

assert __debug__


def mask_positions():
    h = list(range(16)) + list(range(24, 39))
    g = list(range(27)) + [64, 68, 72, 76]
    assert all(
        len(u) == 31 and sum(comb(j, k + 1) for k, j in enumerate(u)) < 2**98
        for u in [g, h]
    )
    x = [0] * 128
    for t in range(41):
        x[2 * t] = 1 + (t >= 31)
    y = [sum(x[(i - j) % 128] * (1 if i >= j else -1) for j in h) for i in range(128)]
    assert y[16:24] == [8] * 8 and all(abs(a) <= 62 for a in y)
    a = [0] * 128
    for t in range(8):
        a[t * 4 + 48 * (t // 4)] = lowd(y[16 + t])
    slots = [a[76 - j] for j in g if a[76 - j]]
    assert slots == [-8] * 8 and 48 * 30 + 2 == 1024 + 418
    observed = Counter(
        mid(sum(u * v for u, v in zip(slots, s))) for s in product((-1, 1), repeat=8)
    )
    assert [observed[j - 4] for j in range(9)] == [comb(8, j) for j in range(9)]
    print("physical fixed history at 418 coordinate 76", sorted(observed.items()))


def geometry():
    codes = modes(5)
    assert len(codes) == 46
    assert Q(708, 1000) ** 2 > Q(1, 2)
    weights = [0] * 121 + [15, 15, 45, 45, 45, 127, 245]
    assert sum(weights) == 537
    assert (
        max(
            sum((2 - ((i + k) % 4 == 0)) * v for i, v in enumerate(weights))
            for k in range(4)
        )
        == 1029
    )
    assert Q(1029, 245 * 224) == Q(3, 160)
    for key in codes:
        n, g, z = feature(key)
        assert n <= 64
        for x in orbit(key):
            assert feature(x) == (n, g, z)
            for a, b, c, d in product((-8, 8), repeat=4):
                for p in [(a, b + c, d, c - b), (a + b, c + d, d - c, b - a)]:
                    assert abs(sum(t * u for t, u in zip(x, p))) <= n
    print("packed directions, loss and rotated energies", len(codes))


def exact_witness():
    c = lambda x: C[x % 256]
    keys = modes(5)
    for lo in (32000, 28000, 22000, 16000):
        prefix = "range" + str(lo)
        entries = Path(prefix + ".checks").read_text().splitlines()[2 + len(keys) :]
        vals = Path(prefix + ".exact").read_text().splitlines()
        assert len(entries) == len(vals) > 0
        for line, v in zip(entries, vals):
            t, *w = map(int, line.split())
            k, n, err, *point = map(int, v.split())
            assert k == t and len(w) == 32 + len(keys)
            x = point[:4]
            score = 0
            for s in (1, -1):
                a = sum(mid(s * abs(i)) ** 2 for i in x[::2])
                b = sum(mid(s * abs(i)) ** 2 for i in x[1::2])
                score += 200000 * 100000 * max(0, a + b - 2 * t)
                score -= 200000 * sum(
                    (max(0, a - 4 * i) + max(0, b - 4 * i)) * m
                    for i, m in enumerate(w[:32])
                )
            for z, weight in zip(keys, w[32:]):
                score -= Q(
                    weight
                    * 100000
                    * sum(c(sum(i * j for i, j in zip(q, x))) for q in orbit(z)),
                    2 * R,
                )
            assert abs(score - n) + Q(8 * 100000 * sum(map(abs, w[32:])), R) <= err
    print("independent 256-angle charges at all maximizing witnesses")


def peak_rows():
    rates, p = quotes()
    lowsets = {(h, int(c), l, r): i for h, c, l, r, i in lows()}
    middles = dict(mids())
    for tag in ["hi25000", "hi300000", "hi860160", "universal", "tensor"]:
        records = gettable(tag)
        if tag == "tensor":
            extra = dict(extras())
            chosen = {(l, r): x for l, r, x in paired_inputs()}
        for t in (
            0,
            13,
            len(records) // 3,
            2 * len(records) // 3,
            len(records) - 2,
            len(records) - 1,
        ):
            h, c, l, r, u, s, *ans = records[t]
            if tag == "tensor":
                atoms = combine(
                    middle4(),
                    universal_h(u),
                    low(-3) if l < 0 else chosen[l, r],
                    extra[h],
                )
            else:
                z = lowsets[h, c, l, r]
                if tag == "universal":
                    atoms = combine(middle4(), universal_h(u), *z)
                else:
                    atoms = combine(middles[u], bound_high(int(tag[2:])), *z)
            for j in range(4):
                floor = [(x - 1) * COPIES[j] * 64 * s for x in p[j]]
                assert ans[j] == pq.peak(rates[j // 2], floor, atoms, j, 0)
    print("checked 120 tariff peaks by original implementation")


def witness_scan():
    for line in open("verified.log"):
        name, s, b, x, i, j, y, a, c = line.split()
        single = name == "selector.lay"
        s, b, x, i, j, y, a, c = map(int, [s, b, x, i, j, y, a, c])
        if (s, single) not in [(3, True), (4, False), (8, True), (7, False)]:
            continue
        table = {}
        file = iter(open(f"cert{s}.txt"))
        firstline = next(file)
        assert list(map(int, firstline.split())) == [s, b]
        for index in product(range(4), range(4), [0, 2]):
            n, *v = map(int, next(file).split())
            assert len(v) == 2 * n
            table[index] = list(zip(v[::2], v[1::2]))
        root = Layout()
        root.row(i, single)
        root.col(j, single)
        start = 152 + int(i >= 256)
        fmark = {3 * c % 64 for c in range(start, start + 32)}
        assert len(fmark) == 32 and not (fmark & {r ^ 32 for r in fmark})
        total = 32 * sum(root.g) * b
        use = single or 6 * j // 256 == (6 * j + 4) // 256
        for t in range(512):
            v = (171 * t % 512) // 16
            l = v if v in fmark else v + 32
            m = int(l in root.mark) + 2 * int((l ^ 32) in root.mark)
            for z in [0, 512]:
                p = 171 * (t - 1) % 512 + z
                u = up(root.g[p // 16], 250) * 250
                if use and 224 <= p < 352:
                    slot = p // 16 - 14
                    u += packet(p % 16, slot) - first(True)[slot]
                total += min(
                    d * u + e for d, e in table[m, band(t), 2 if v == 8 else 0]
                )
        assert total == x
        root = Layout()
        root.row(a, single)
        root.col(c, single)
        assert y == sum(
            16 * min(5011091, 265454 + up(up(v, 250) * 250 * 6801, 32)) for v in root.g
        )
    print("independently expanded per-column maximizers and middle counts")


def old():
    assert (
        "all 32 saved bounds reproduced"
        in (root / "pooledcost/coupled/middle/verify.log").read_text()
    )
    assert (
        "verified interval parity masses"
        in (root / "pooledcost/coupled/side/conditional_check.log").read_text()
    )
    for n in ["b0", "lift"]:
        a = (
            Path("../moments") / ("b0mid.log" if n == "b0" else "lift.log")
        ).read_text()
        if n == "lift":
            assert all(
                v in a for v in ["199531707910299", "41405204680430", "227626614540147"]
            )
        else:
            assert a == (root / "pooledcost/quotient/b0mid.log").read_text()
    table = [[] for i in range(8)]
    for line in open("../moments/slice_check.log"):
        b, c, n, t, g, *rest = line.split()
        if int(n) >= 5:
            table[int(b)].append((int(g), int(rest[-1])))
    assert tuple(map(tuple, table)) == FEE
    print("verified old hinge, parity, lift and slice inputs")


if __name__ == "__main__":
    mask_positions()
    geometry()
    exact_witness()
    peak_rows()
    witness_scan()
    old()
