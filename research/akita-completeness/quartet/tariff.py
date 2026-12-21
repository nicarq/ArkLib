import sys
from fractions import Fraction
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "pairedlanes"))
import totals_mean as paired

PPB = 10**9
SCALE = 10**12


def coefficients():
    rates, bases, point = paired.read_prices()
    spectra = paired.read_spectra()
    assert paired.CAPS[0] == 6100 and paired.ALT == Fraction(15, 1000)
    for name in paired.NAMES:
        offset = bases[name] + point
        for power in range(2, 5):
            for digit in range(8):
                cost = paired.CENTER[power] + spectra[digit, 6100][power]
                if power == 3:
                    cost += paired.ALT * paired.FLAT[3]
                offset += rates[name, digit][power] * cost
        slope = sum(rates[name, digit][4] * paired.FLAT[4] for digit in range(8)) / PPB
        assert (offset * SCALE).denominator == (slope * SCALE).denominator == 1
        yield name, int(offset * SCALE), int(slope * SCALE)


def scaled(value, unit):
    raw = value * unit
    assert raw.denominator == 1
    return raw.numerator


def emit_inputs():
    rates, bases, fee = paired.read_prices()
    spectra = paired.read_spectra()
    print("import Statement\n\nnamespace PairedLanes.Pricing\n")
    print("-- pairedlanes/prices_mean.log, baseline and point fee rows.")
    print(f"def directBase : ℕ := {bases['direct']}")
    print(f"def responseBase : ℕ := {bases['response']}")
    print(f"def pointFee : ℕ := {scaled(fee, SCALE)}\n")
    print("abbrev Triple := ℕ × ℕ × ℕ\n")
    print(
        "-- pairedlanes/atoms_mean.log at 6100 and prices_mean.log, powers two through four."
    )
    print("def digits : List (Triple × Triple × Triple) := [")
    for d in range(8):
        spectrum = tuple(scaled(x, 1000) for x in spectra[d, 6100][2:])
        direct, response = (
            tuple(scaled(x, 10**6) for x in rates[name, d][2:])
            for name in ("direct", "response")
        )
        print(f"  ({spectrum}, {direct}, {response})" + ("," if d < 7 else "]"))
    print("\ntheorem digit_count : digits.length = 8 := rfl\n\nend PairedLanes.Pricing")


def report(ppb):
    schedule = (HERE.parent / "refs/schedule-catalog.tsv").read_text().splitlines()[93]
    columns = schedule.split("\t")
    assert columns[0] == "fp32_dense" and int(columns[5]) == 73231
    print("Plan and scheduled bytes", columns[0], columns[5])
    old = (HERE.parent / "pairedlanes/totals_mean.log").read_text().splitlines()
    for name, offset, slope in coefficients():
        assert slope > 0
        print(name, "trillionths of a ppb, offset and slope", offset, slope)
        for price in (4000000, *ppb):
            value = Fraction(offset + slope * price, SCALE)
            cap = ceil(value)
            if price == 4000000:
                assert f"{name} paired per mille 15 4 ppb {cap}" in old
            print(name, "quartic ppb", price, "price ppb", value, "ceiling", cap)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    if sys.argv[1:] == ["--lean"]:
        emit_inputs()
    else:
        report([int(price) for price in sys.argv[1:]])
