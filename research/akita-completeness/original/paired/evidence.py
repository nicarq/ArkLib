import csv
import json
from hashlib import sha256
from pathlib import Path


def rows(name):
    with open(name) as f:
        return list(csv.DictReader(f))


def sha(p):
    return sha256(Path(p).read_bytes()).hexdigest()


def stats(q):
    return [int(v["delta"]) for v in q]


def rate(q):
    return [100 * int(v["changed"]) / int(v["length"]) for v in q]


def table(cohort, name):
    filtered = [x for x in changes if x["pair"] in cohort and int(x["level"]) >= 3]
    print(name)
    for level in range(3, 7):
        q = [x for x in filtered if int(x["level"]) == level and x["object"] == "input"]
        z = [x for x in filtered if int(x["level"]) == level and x["object"] == "z"]
        v = stats(q)
        print(
            level,
            "n",
            len(q),
            "signed range",
            min(v),
            max(v),
            "digit change pct",
            round(min(rate(q)), 2),
            round(max(rate(q)), 2),
            "z change pct",
            round(min(rate(z)), 2),
            round(max(rate(z)), 2),
            "nz",
            sum(a["old_index"] != a["new_index"] for a in z),
        )


controls = rows("controls.csv")
changes = rows("deltas.csv")
pairs = rows("pairs.csv")
attempts = rows("attempts.csv")
assert len(controls) == 70 and len(pairs) == 40
fixed = [
    r for r in controls if r["trial"].startswith("iid") and "-1" == r["trial"][5:7]
]
fresh = [
    r for r in controls if r["trial"].startswith("iid") and r["trial"][5:11] == "-fresh"
]
assert len(fixed) == len(fresh) == 24
for k in ["slot_hash", "field_hash", "rawfield_hash"]:
    assert len({r[k] for r in fixed}) == 1 and len({r[k] for r in fresh}) == 12
for k in ["proof", "commitment"]:
    assert sha(f"runs/stock/{k}") == sha(f"runs/random-native/{k}")
    print(k, sha(f"runs/stock/{k}"))
for g in [fixed, fresh]:
    print(
        "all tries",
        sum(int(x["tries"]) for x in g),
        "runs",
        len(g),
        "fields",
        sum(int(x["fields"]) for x in g),
    )
    print("distinct setups", len({r["setup_sha256"] for r in g}))
    table({r["trial"] for r in g}, g[0]["trial"])
print(
    "fresh common attempts",
    sum(int(x["common_previews"]) for x in pairs if x["base"].startswith("iid")),
)
print("max nonce", max(int(x["nonce"]) for x in attempts))
print("attempts without z", sum(x["z_length"] == "NA" for x in attempts))
print(
    "word rejection count",
    sum(
        json.loads(p.read_text())["rejected"]
        for p in Path("samples").glob("*/parameters.json")
    ),
)
print("setup pairs changed", sum(r["oldword"] != r["newword"] for r in pairs))
print("sampler checks", len(pairs), "pinned + sampled")
