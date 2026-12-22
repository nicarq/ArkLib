from guide import (
    Q,
    S,
    GAP,
    DEBIT,
    SELECT,
    quotes,
    ceil,
    root,
    Path,
    COPIES,
    cv,
    tariff,
    json,
)
from hashlib import sha256

assert __debug__
FLOOR = -62_000_000_000
FACTOR = Q(5000000001, 5000000000)
ETA = Q(220, 10**12)


def total_price(raw, c):
    budget = ceil((raw - FLOOR) * FACTOR + (S - FLOOR) * ETA)
    knee = Q(S - FLOOR, c)
    assert 3 <= c <= 8 and Q(3, 5) * knee <= S / 2
    value = Q(1000, 199) / GAP * (S - DEBIT * (knee - Q(budget, c)))
    return ceil(10**9 * value), c, raw, budget


def verify():
    h = sha256((root / "pooledcost/Statement.lean").read_bytes()).hexdigest()
    assert h == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    print("Statement.lean", h)
    q = 2**32 - 99
    _, p = quotes()
    assert FLOOR <= -8 * sum((x[0] - 1) * a * b for x, a, b in zip(p, cv.BANDS, COPIES))
    c = json.load(open(tariff))[0]
    g = c[:2]
    for x in c[2:]:
        g.append(max(x, 2 * g[-1] - g[-2]))
    assert Q(g[-1] - g[-2], 50) * (Q(2**32, q) ** 4 + Q(9, 2 * q * q)) <= 14246000

    def fee(x, y):
        return x * x / 16 + y * y / 158256400

    hard = 14246000 * (
        176 * fee(Q(1734790, 10**9), Q(16629482, 10**6))
        + 1024 * fee(Q(193, 10**9), Q(11369, 10**6))
    )
    b1 = 14246000 * 16 * fee(Q(772, 10**9), Q(45476, 10**6))
    assert ceil(hard) == 4853 and ceil(b1) == 1
    assert Q(1) / (1 - Q(17272, 10**14)) <= FACTOR
    raw = (
        3 * Q(1, 2**128)
        + 218 * Q(1, 2**289)
        + Q(1, 2**244)
        + 8 * Q(1, 2**199)
        + 3 * Q(1, 2**95)
    )
    assert (raw + Q(1, 2**44000)) * SELECT + Q(204, 10**12) < ETA
    assert Q(448 * 83776, 126976) < 296
    assert Q(3 * 54408, 1000 * 126976) < Q(1286, 10**6)
    for x in range(-8, 8):
        for y in range(-8, 8):
            for z in range(-8, 8):
                a = x + 16 * y + 256 * z
                assert 126976 * z * z <= 3 * a * a + 83776
                assert abs(a) >= 120 * abs(z)
    assert 8 * Q(1, 2**199) + 218 * Q(1, 2**289) + Q(1, 2**244) + 3 * Q(1, 2**95) + Q(
        1, 2**44000
    ) < Q(1, 10**12)
    bands = json.load(open("bands.json"))
    assert bands[0][0] == 0 and bands[-1][1] > 430080
    assert all(x[1] == y[0] for x, y in zip(bands, bands[1:]))
    for t, z in [
        (0, 44741879),
        (56, 8345232),
        (72, 3593230),
        (84, 1643804),
        (88, 1178751),
        (92, 904542),
    ]:
        assert max(w[t // 4] for low, high, w in bands) <= 224 * z
    mu = Q(44741879 * 112, 10**6)
    assert mu <= Q(5011091, 1000)
    print(
        "one middle side",
        float(mu),
        "all middle",
        ceil(1024 * mu),
        "low plus middle",
        8388219 + ceil(1024 * mu),
    )
    print(
        "columns below are billionths, price slope, preselection allowance, rounded budget"
    )
    whole = []
    for line in open("mesh.log"):
        if line.startswith("worst"):
            _, s, n, v, *_ = line.split()
            assert int(n) == 497
            whole.append(total_price(int(v[1:-1]), int(s)))
    assert len(whole) == 4
    print("unrestricted", min(whole))
    for kind in ["whole.lay", "selector.lay"]:
        values = []
        lp = set()
        for line in open("verified.log"):
            t, s, b, x, i, j, v, r, c = line.split()
            if t != kind:
                continue
            values.append(total_price(ceil(Q(int(x), 2)) + 4853, int(s)))
            lp.add(int(v))
        assert len(values) == 6 and len(lp) == 1
        print(
            kind,
            "charge",
            min(values),
            "middle",
            ceil(Q(lp.pop(), 1000) * FACTOR + Q(14336 * 1024, 10**12)),
        )
    for line in open("missing.log"):
        kind, n, z, i, j = line.split()
        risk = Q(int(z), 1000) * FACTOR + Q(14336 * int(n), 10**12)
        print(
            kind, "no T1 count, total and average", n, ceil(risk), ceil(risk / int(n))
        )


if __name__ == "__main__":
    verify()
