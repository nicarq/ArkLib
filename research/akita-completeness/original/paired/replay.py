"""Python 3, standard library only. Evaluate the two cohorts in summary.csv."""

import csv
import math
import pathlib
import sys

P = (
    pathlib.Path(sys.argv[1])
    if len(sys.argv) > 1
    else pathlib.Path(__file__).with_name("summary.csv")
)
rows = list(csv.DictReader(P.open()))
critical = 6
nulltail = sum(math.comb(12, k) * 9 ** (12 - k) for k in range(critical, 13)) / 10**12
print("Conditional four-test familywise level", 4 * nulltail)
for cohort in ("fixed", "fresh"):
    group = [r for r in rows if r["cohort"] == cohort]
    assert len(group) == 12 and len({r["trial"] for r in group}) == 12
    print(
        cohort,
        "12 paired setups. Pairs with a changed first-passing nonce",
        sum(r["before"] != r["after"] for r in group),
    )
    for name in ["S3", "S4", "S5", "T"]:
        v = [int(r["delta_" + name]) for r in group]
        assert all(
            int(r["new_energy_" + name]) - int(r["old_energy_" + name])
            == int(r["delta_" + name])
            for r in group
        )
        counts = sum(abs(x) >= 10000 for x in v)
        rms = math.sqrt(sum(x * x for x in v) / len(v))
        proxy = math.sqrt(5242880 / 2) * rms
        print(
            name,
            "hits",
            counts,
            "range",
            min(v),
            max(v),
            "rms",
            round(rms, 1),
            "sample sqrt proxy",
            round(proxy),
            "reject p <= 0.1, fixed tape"
            if cohort == "fixed" and counts >= critical
            else "",
        )
