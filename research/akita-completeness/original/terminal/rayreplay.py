from hashlib import sha256
from itertools import groupby, product
from math import exp, log, log1p
from pathlib import Path
from statistics import mean, pstdev

assert __debug__


def lines(name, digest):
    data = Path(__file__).with_name(name + ".txt").read_bytes()
    assert sha256(data).hexdigest() == digest
    return map(str.split, data.decode().splitlines())


def principal(u, v):
    mu, f, D, F2 = map(float, u[8:12])
    direct = float(u[14])
    z, e, i, zz, zo, pq, oo, qq = map(float, u[16:24])
    ray = float(v[2])
    chi, _, J, H, lg, eg, lb, eb, li, ei = map(float, v[10:])
    diff = ray - H - 66.69931182567463 - 3 * chi - 0.9793135114276363 * (lg + lb + li)
    assert abs(diff) < 6e-8
    gap = 3 * (mu - direct)
    assert gap >= -2e-6 and H >= 0
    s = 5.6e-6
    rest = lb + s * eb
    opening = (
        min(lg + s * eg, 14.4)
        + 0.2 * log1p(5 * rest + 15 * rest**2)
        + li
        + s * ei
        - 0.24
    )
    excess = 3 * (mu - 23.2 - chi) - opening + J
    gram = zz + zo + 2 * pq + oo + qq
    a = 1.4
    ell = (6 * 0.625**2 + 1.05**2) / 7.72715
    assert D <= z + e + i - 1152 - 2 * mu + 2 * a + gram / (4 * a) + 0.0001
    assert F2 <= 2 * a * (z + e - 1152 - 46 * ell) - a * a * 896 + gram + 0.0001
    assert 2 * max(0, f - a) ** 2 <= gram - pq + 0.0001
    ez = round(z * 1e6 / 224)
    assert abs(z * 1e6 / 224 - ez) < 0.0001
    assert (
        abs((e + i) * 1e6 / 224 - (1155840 + eg + eb + 21504 + ei + 2400 * 56)) < 0.0001
    )
    prices = tuple(
        d * (mu - 23.2)
        + t * (ez - 10000000 + eg + eb)
        + r * ei
        + h * (gram - 192)
        + 0.03 * max(0, gram - 300)
        for d, t, r, h in product((0, 3), (0, 7e-6), (0, 5.6e-6), (0, 0.006665))
    )
    return H, gap, excess, gram, prices


def diagnostics(records):
    for name, series in zip(
        ("centered", "triple gap", "word excess", "Gram"),
        zip(*(r[1][:4] for r in records), strict=True),
        strict=True,
    ):
        print(name, min(series), mean(series), max(series))

    def log_means(block):
        return [
            log(mean(map(exp, w))) for w in zip(*(r[1][-1] for r in block), strict=True)
        ]

    pooled = log_means(records)
    per_archive = [
        max(log_means(block)) for _, block in groupby(records, key=lambda r: r[0])
    ]
    assert len(pooled) == 16 and len(per_archive) == 28
    print("corner log means", max(pooled), max(per_archive))


def read():
    records = []
    cash = lines(
        "cashreplay", "32c7c37f336a80ac17079b3395f0b744ba4960d96b848bb3cc08c1b5dd23b9e0"
    )
    ray = lines(
        "rayreplay", "39bbd5c0eeab9dccef839876f3e3c264584bb1f64f8721f2250109fcfbf7c490"
    )
    for u, v in zip(cash, ray, strict=True):
        assert u[:2] == v[:2] and len(u) == 24 and len(v) == 20
        mu, f, D, F2 = map(float, u[8:12])
        direct = float(u[14])
        q, price, *_, val = map(float, v[2:10])
        chi, logD, J = map(float, v[10:13])
        assert abs(q - 3 * direct - 3 * 1.5 * 6 * 0.625**2 / 7.72715) < 0.000003
        extra = principal(u, v)
        if u[1] == "0":
            continue
        records.append((u[0], extra))
        assert f <= 8 and D <= 1350 and F2 <= 2200
        A = 3 * (mu - 23.2 - chi) - logD
        assert 1.29219 < J < 1.53502 and A + J < 2.29805
        yield mu, J, A + J, 3 * mu - q, price, 3 * (mu - 23.2) + val, val

    diagnostics(records)


rows = list(read())
assert len(rows) == 2240
for name, series in zip(
    ["leading", "J", "A+J", "gap", "cost", "test", "deficit"],
    zip(*rows, strict=True),
    strict=True,
):
    print(
        name,
        len(series),
        *(
            round(x, 6)
            for x in (min(series), mean(series), max(series), pstdev(series))
        ),
    )
for a in [4, 5, 6, 6.5]:
    e = [max(0, exp(3 * max(0, r[0] - 23.2)) - 1 - exp(a - r[-1])) for r in rows]
    print(a, mean(e), max(e), sum(bool(z) for z in e))
