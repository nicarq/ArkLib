import itertools
from functools import cache
from hashlib import sha256
from pathlib import Path

from certificate import F, column, up

CAP = 512 * 10**9


@cache
def at(e, s, t):
    return [
        x + y
        for x, y in zip(
            column(e, 0, F(10000 - s, 10000), True),
            column(e, 1, F(10000 - t, 10000), True),
            strict=True,
        )
    ]


def tilts(e):
    return (
        min(430, 5 * round((F(17500000, e) + 50) / 5)),
        min(430, 5 * round((F(19000000, e) + 45) / 5)),
    )


def build(rows=at):
    knots = (
        [1]
        + list(range(1000, 20000, 1000))
        + list(range(20000, 45000, 500))
        + list(range(45000, 56000, 250))
        + list(range(56000, 82000, 500))
        + list(range(82000, 151000, 1000))
    )
    costs = {0: 0}
    for l, r in itertools.pairwise(knots):
        s, t = tilts((l + r) // 2)
        a, b = rows(l, s, t), rows(r, s, t)
        for e in range(up(l, 50) * 50, r + 1, 50):
            price = max(
                up((r - e) * x + (e - l) * y, r - l) for x, y in zip(a, b, strict=True)
            )
            costs[e] = min(price, costs.get(e, CAP))
    current = CAP
    for e in reversed(range(50, knots[-1] + 1, 50)):
        current = min(current, costs[e])
        costs[e] = current if e * 372 >= 496**2 else 0
    first = min(e for e, v in costs.items() if v == CAP)
    assert first == max(e for e, v in costs.items() if v < CAP) + 50
    return [costs[e] for e in range(0, first + 1, 50)]


def main():
    costs = build()
    assert all(a <= b for a, b in itertools.pairwise(costs))
    assert costs[53750 // 50] == 972115269
    assert costs[51500 // 50] == 647383137
    assert F(costs[53750 // 50], 10**9) ** 4096 < F(1, 2**167)
    assert F(costs[51500 // 50], 10**9) ** 4096 < F(1, 2**2569)
    print("first capped", 50 * (len(costs) - 1))
    print("threshold, largest tested cap, certified price")
    for t in (490, 500, 560, 980, 1200):
        j = max(j for j, x in enumerate(costs) if x <= t * 10**6)
        print(t, 50 * j, costs[j])
    print("energy, price")
    for E in (
        40000,
        43000,
        45000,
        46000,
        48000,
        50000,
        51500,
        52000,
        53000,
        53500,
        53700,
        54000,
        60000,
        80000,
        104000,
        110000,
        125000,
        140000,
    ):
        print(E, costs[E // 50])
    data = "".join(f"{j * 50} {x}\n" for j, x in enumerate(costs)).encode("ascii")
    print("sha256", sha256(data).hexdigest())
    from argparse import ArgumentParser

    parser = ArgumentParser()
    parser.add_argument("--emit", type=Path)
    output = parser.parse_args().emit
    if output is not None:
        output.write_bytes(data)
    elif Path(__file__).with_name("fourier.txt").read_bytes() != data:
        raise ValueError("generated file differs from fourier.txt")
    else:
        print("Verified fourier.txt")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
