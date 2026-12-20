from fractions import Fraction
from math import ceil
from os import environ
from pathlib import Path

from totals_mean import NAMES, read_prices

SRC = Path(environ.get("SRC", Path(__file__).resolve().parent.parent))


def span_errors():
    table = {}
    path = SRC / "oneextension" / "incidence_one.log"
    for line in path.read_text().splitlines():
        if line.startswith("digit "):
            key, d, *values = line.split()
            assert key == "digit" and values[:3] == ["errors", "times", "10^6"]
            assert len(values) == 6 and int(d) not in table
            table[int(d)] = (0, 0, *(Fraction(int(k), 10**6) for k in values[-3:]))
    assert set(table) == set(range(8))
    return table


def replay():
    rates, bases, fee = read_prices()
    table = span_errors()
    for name in NAMES:
        costs = [
            sum(rates[name, d][r] * table[d][r] for d in range(8)) for r in range(2, 5)
        ]
        value = bases[name] + ceil(sum(costs) + fee)
        print(
            name,
            "base",
            bases[name],
            "upper increments",
            *map(ceil, costs),
            "total",
            value,
        )
        assert value < (3092805 if name == "direct" else 625404)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    replay()
