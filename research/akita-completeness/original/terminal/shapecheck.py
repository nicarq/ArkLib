import csv
from pathlib import Path

from pairedshape import F, K, ord2, peak, profiles

assert __debug__


def check(file_name):
    with Path(__file__).with_name(file_name).open() as handle:
        records = list(csv.DictReader(handle))
    assert len(records) == 126
    for i, caps in enumerate(profiles):
        entries = [x for x in records if int(x["matrix"]) == i]
        assert len(entries) == len({r["run"] for r in entries}) == 63
        keys = list(entries[0])[2:]
        limits = (*caps, K, peak, F(".015"), F(".015"), ord2)
        for k, cap in zip(keys, limits, strict=True):
            low = k in ("pin", "absent")
            bound = (min if low else max)(F(r[k]) for r in entries)
            assert bound > cap if low else bound < cap
            print(i, k, float(bound), float(cap))
        assert sum(F(r["sq"]) > 350 for r in entries) == 63 * i
    print("Checked the two profiles in 63 recorded inputs.")


if __name__ == "__main__":
    check("shapeinputs.csv")
    check("shapeinputs5.csv")
