from fractions import Fraction as F
from pathlib import Path

from aggregate import ROW
from support_layout import COMPLETE, LABELS, support


def reported():
    lines = Path("../README.md").read_text().splitlines()
    for line in lines:
        if not line.startswith("| "):
            continue
        cells = [t.strip() for t in line[1:-1].split("|")]
        if not cells[1].isdigit():
            continue
        assert len(cells) == 6
        yield tuple(map(int, cells[1:4])) + (int(F(cells[4]) * 1000), int(cells[5]))


def expected():
    rows = {}
    for row in Path("summary.log").read_text().splitlines():
        key, *vals = ROW.fullmatch(row).groups()
        assert key not in rows
        rows[key] = tuple(map(int, vals))
    names = (
        "all_active",
        "D23",
        "D31",
        "D36",
        "D40",
        "D43",
        "D45",
        "D47_one_interior_or_fewer",
        "D47",
        "marginal8",
        "marginal10",
        "marginal12",
        "marginal16",
        "slots8",
        "slots10",
        "slots12",
        "two9",
    )
    return [rows[n] for n in names]


def cases():
    for r in range(66, 109):
        for s in range(r + 1, 109):
            assert len(COMPLETE[r] | COMPLETE[s]) >= 44
            assert len(COMPLETE[r] | LABELS[s]) >= 46
            assert len(COMPLETE[s] | LABELS[r]) >= 46
            if s - r >= 2:
                assert len(LABELS[r] | LABELS[s]) >= 48
            if len(LABELS[r] | LABELS[s]) <= 47:
                assert r % 8 != s % 8
    for active in (frozenset(range(204)), frozenset(range(4, 1024, 5))):
        value = support(active)
        assert value[0] == 204
        print("204-label support", min(active), value)
        assert (value[2] > 0) == (min(active) == 4)
    print("Checked all 903 unordered two-row cases")


if __name__ == "__main__":
    cases()
    assert list(reported()) == expected()
    print("All 17 report rows match the summary")
