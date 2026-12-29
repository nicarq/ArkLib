import csv
import json
import subprocess
from pathlib import Path

lvs = ("S3", "S4", "S5", "T")
with open("pairs.csv") as file:
    pairs = list(csv.DictReader(file))
with open("deltas.csv") as file:
    deltas = list(csv.DictReader(file))
with open("summary.csv", "w") as out:
    w = csv.writer(out, lineterminator="\n")
    w.writerow(
        ["cohort", "trial", "offset", "before", "after"]
        + [
            f"{field}_{level}"
            for field in ["delta", "changed", "old_energy", "new_energy", "z_delta"]
            for level in lvs
        ]
    )
    for i in range(24):
        h = Path("samples") / f"{i:02d}"
        d = json.loads((h / "parameters.json").read_text())
        pair = f"iid{i:02d}-{d['tape']}-{d['index']}"
        (p,) = [q for q in pairs if q["pair"] == pair]
        assert int(p["different_slots"]) == int(p["different_fields"]) == 0
        assert int(p["fields"]) == 498 and int(p["slots"]) == 505
        assert int(p["oldword"]) == d["old"] and int(p["newword"]) == d["new"]
        values = [
            q
            for q in deltas
            if q["pair"] == pair and q["object"] == "input" and int(q["level"]) >= 3
        ]
        responses = [
            q
            for q in deltas
            if q["pair"] == pair and q["object"] == "z" and int(q["level"]) >= 3
        ]
        assert [int(q["length"]) for q in values] == [755712, 252416, 114688, 81152]
        assert [q["level"] for q in responses] == ["3", "4", "5", "6"]
        assert all(
            int(q["delta"]) == int(q["new_energy"]) - int(q["old_energy"])
            for q in values
        )
        w.writerow(
            [
                "fixed" if i < 12 else "fresh",
                i,
                d["index"],
                p["old_indices"].replace(",", "/"),
                p["new_indices"].replace(",", "/"),
            ]
            + [
                q[k]
                for k in ["delta", "changed", "old_energy", "new_energy"]
                for q in values
            ]
            + [q["delta"] for q in responses]
        )
print(
    "max RSS",
    max(
        int(l.split()[0])
        for p in Path("runs").glob("*/stderr")
        for l in p.read_text().splitlines()
        if "maximum resident set size" in l
    ),
)
subprocess.run(["python3", "-B", "replay.py"], check=True)
