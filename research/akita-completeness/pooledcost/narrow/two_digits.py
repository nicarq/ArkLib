from paired import *


def outcome(a, b):
    return (224 * a * a - 4640) * (224 * b * b - 4640)


def replay():
    vals = [max(0, *[pi(i, e - 4816) for i in range(4)]) for e in range(14337)]
    assert all(v <= 375 * den * (e - 4640) ** 2 for e, v in enumerate(vals))
    assert any(v > 374 * den * (e - 4640) ** 2 for e, v in enumerate(vals))
    words = range(-8, 8)
    diag = F(416, 224**2)
    nominal = Counter()
    for u in words:
        nominal[abs(u), abs(u)] += diag / 16
        for v in words:
            nominal[tuple(sorted((abs(u), abs(v))))] += (1 - diag) / 256
    assert len(nominal) == 45 and sum(nominal.values()) == 1
    val = sum(w * outcome(i, j) for (i, j), w in nominal.items())
    mn = min(outcome(i, j) for i, j in nominal)
    mx = max(outcome(i, j) for i, j in nominal)
    assert val == 157352 + (4816 - 4640) ** 2
    assert mx - mn == 139001856
    print(
        "basis entries, mean, smallest, largest, span",
        len(nominal),
        val,
        mn,
        mx,
        mx - mn,
    )
    for delta in [0, 500, 1000, 1500, 2000, 2200, 2250, 2300]:
        mse = val + F(delta, 10**6) * (mx - mn)
        z = ceil(SEL * 992 * 375 * mse)
        print(
            "TV ppm, second moment, integral, multiplier ppb, charge ppb",
            delta,
            mse,
            z,
            *report(z),
        )
    for v in [188328, 300000, 400000, 500000]:
        z = ceil(SEL * 992 * 375 * v)
        print(
            "raw second moment, integral, multiplier ppb, charge ppb", v, z, *report(z)
        )


if __name__ == "__main__":
    replay()
