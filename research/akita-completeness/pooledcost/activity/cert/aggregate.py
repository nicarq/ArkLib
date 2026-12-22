import re
from fractions import Fraction as F
from pathlib import Path

from common_report import PPB, compare
from observations import g

FILES = (
    "dense",
    "last",
    "sparse",
    "marginal",
    "uneven",
    "farther",
    "farther29",
    "concentrated",
    "endpoint",
    "beyond",
    "cliff",
    "cliff29",
    "larger",
    "larger29",
    "edges47",
    "narrow47",
    "dual",
    "dual29",
    "dual45",
    "dual47dead",
    "extinguished",
)
ROW = re.compile(
    r"^summary (.+) (\d+) (\d+) balance (-?\d+) threshold (\d+) joint (\d+)$"
)


def checked(file):
    lines = Path(file + ".log").read_text().splitlines()
    rows = []
    cases = []
    for line in lines:
        if line.startswith("case "):
            cases.append(tuple(map(int, line.split()[-2:])))
        if line.startswith("summary "):
            label, m, x, bal, threshold, joint = ROW.match(line).groups()
            m, x, bal, threshold, joint = map(int, (m, x, bal, threshold, joint))
            if cases:
                assert (m, x) == tuple(map(max, zip(*cases)))
                if label.startswith(("interior", "one47")):
                    assert len(cases) == 43
                cases = []
            if not label.startswith("alternative"):
                assert x + bal == 3964740
                assert F(1, PPB) + F(200, 199) * (
                    F(1, 65536) + g(F(threshold, 1000)) * m / PPB
                ) <= F(joint, PPB)
                assert joint <= 4000000
                rows.append((label, m, x))
    assert not cases and rows
    return rows


PROFILES = {file: checked(file) for file in FILES}


def show(label, items):
    values = []
    for token in items:
        file, _, pattern = token.partition("/")
        batch = [(m, x) for k, m, x in PROFILES[file] if k.startswith(pattern)]
        assert batch, token
        if file == "last":
            if label == "D31":
                batch = batch[-1:]
            if label == "D36":
                batch = batch[:-1]
        values.extend(batch)
    compare(label, values)


if __name__ == "__main__":
    assert F(1, PPB) + F(200, 199) * (F(1, 65536) + F(3964740, PPB)) <= F(1, 250)
    show("all_active", ["dense/full"])
    show("D23", ["dense/ends23", "dense/interior23"])
    show("D31", ["dense/ends31", "dense/interior31", "last"])
    show("D36", ["dense/ends36", "dense/interior36", "last"])
    show(
        "D40",
        [
            "farther/wide40",
            "farther/early43",
            "farther/interior40",
            "farther29",
            "concentrated",
            "marginal/marginal8",
        ],
    )
    show(
        "D43",
        [
            "endpoint",
            "beyond/interior43",
            "cliff/concentrated",
            "cliff29",
            "marginal/marginal8",
        ],
    )
    show(
        "D47_one_interior_or_fewer",
        ["larger", "larger29", "edges47", "narrow47", "marginal/marginal8"],
    )
    show(
        "D45",
        ["larger", "larger29", "edges47", "narrow47", "marginal/marginal8", "dual45"],
    )
    show(
        "D47",
        [
            "larger",
            "larger29",
            "edges47",
            "narrow47",
            "marginal/marginal8",
            "dual45",
            "dual47dead",
            "extinguished",
        ],
    )
    for file in ("marginal", "sparse", "uneven"):
        for label, m, x in PROFILES[file]:
            compare(label, [(m, x)])
