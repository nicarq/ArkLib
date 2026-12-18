from positions import ROOT, sample, assignments
import sys

sys.path.insert(0, str(ROOT))
from coupled import fixture


def rows(name):
    assert name == "tagged"
    _, columns = assignments(180)
    tags = dict(zip(sorted(sample(180)), columns, strict=True))
    for i in range(1024):
        row = [1]*2560
        if i in tags:
            row[tags[i]] += 1
        yield row


def verify(name):
    assert sum(row.count(2) for row in rows(name)) == 180


if __name__ == "__main__":
    fixture.rows = rows
    fixture.verify = verify
    fixture.stage("tagged")
