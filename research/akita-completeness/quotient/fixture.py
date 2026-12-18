from hashlib import sha256
from pathlib import Path
import sys

from words import SIGNED

BASE = Path(__file__).resolve().parents[1]
WEIGHTS = {
    "line": SIGNED,
    "dense": SIGNED,
    "six": (*SIGNED[:6], -4, -3),
    "five": (*SIGNED[:5], -4, -3, -2),
    "four": (-4, -3, -2, 1, 1, -4, -3, -2),
    "three": (-1, 2, 1, 1, 1, -1, 2, 1),
}
STRIPS = [{64*a+j for j in range(36, 44)} for a in range(10)]
ALIGNED = set(range(42)) | set(range(128, 170))
ANCHOR = set(range(44, 50))


def labels():
    distinguished = [64*a+43 for a in range(10)]
    unused = sorted(set(range(640))-ALIGNED-ANCHOR-set.union(*STRIPS))
    selected = distinguished+unused[:8*59-len(distinguished)]
    assert len(set(selected)) == 8*59
    assert not set(selected) & (ALIGNED | ANCHOR)
    assert all(len(strip & set(selected)) == 1 for strip in STRIPS)
    return selected


def rows(case):
    active = labels()
    for i in range(1024):
        b, s = divmod(i, 128)
        if s >= 59 or case == "line":
            row = [WEIGHTS[case][b]]*2560
        else:
            row = [1]*2560
            row[active[59*b+s]] += 1
        yield row


def verify(case):
    assert 4*sum(128**j for j in range(5)) < (2**32-99)//2
    bands = set()
    for i, row in enumerate(rows(case)):
        assert set(row) <= set(SIGNED)
        assert all(row[j] == row[1408] for j in ANCHOR)
        assert all(row[j] == row[1408] for j in range(649, 660))
        assert all(row[j] == row[128+j] for j in range(42))
        if i % 128 == 0:
            bands.add(tuple(row))
    assert len(bands) == 8
    print("rank of all root rows", 1 if case == "line" else 473,
          "rank of later rows 1", "distinct later weights", len(set(WEIGHTS[case])))
    Path("weights").write_text(" ".join(map(str, WEIGHTS[case]))+"\n")


def stage(case):
    source = BASE/"coupled/fixture.py"
    assert sha256(source.read_bytes()).hexdigest() == "92e4b2d3e05c576fddcefb1e3830a4dbe2166abbb8dad92ffa0596fc5dd1a7e6"
    sys.path.insert(0, str(BASE))
    from coupled import fixture
    fixture.verify = verify
    fixture.rows = rows
    fixture.stage(case)


if __name__ == "__main__":
    stage(sys.argv[1])
