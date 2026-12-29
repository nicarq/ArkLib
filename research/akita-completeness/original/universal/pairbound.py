from hashlib import sha256
from pathlib import Path

import phasetable
from divisor import Q, bit, existing

assert __debug__
ORDINARY = (145, 133, 127, 117, 106, 90, 77, 67, 59, 50, 42, 30, 26)


def budget():
    endpoint, prior = existing()
    total = Q(0)
    previous = 0
    for b, rate in zip(phasetable.schedule, ORDINARY, strict=True):
        total += min(1, 15 * bit(previous)) * bit(rate)
        previous = b
    total += 15 * bit(previous)
    mass = 4 * (total + bit(343)) + endpoint + prior
    print("fraction of 2^-137", float(2**137 * mass), flush=True)
    assert mass < Q(762, 1000) * bit(137)


def load():
    file = Path(__file__).resolve().parents[1] / "l3" / "pairprice.txt"
    assert (
        sha256(file.read_bytes()).hexdigest()
        == "d189f8074ee0c51cac05acd218912ece5ac6489ef03b0155bdfcd5090c949450"
    )
    costs = [tuple(map(int, l.split())) for l in file.read_text().splitlines()]
    assert all(i == j * 50 for j, (i, _) in enumerate(costs))
    return tuple(v for _, v in costs)


def main():
    budget()
    table = load()
    for (b, (u, a, d, _)), rate in zip(
        phasetable.schedule.items(), ORDINARY, strict=True
    ):
        assert phasetable.run(b, 13000, u, a, d, table=table) >= rate


if __name__ == "__main__":
    main()
