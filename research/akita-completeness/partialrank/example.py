from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from coupled import fixture

OFFSETS = (18, 132)
BASIS = 1002
RANK = BASIS + 1
DIAGONALS = [(256*r + start + 2*r)//6 for start in OFFSETS for r in range(60)]
USED = {(256*r + start + 2*j)//6 for start in OFFSETS for r in range(60) for j in range(r+1)}
LATE = set(range(1408, 2560))


def positions():
    free = iter(sorted(LATE - USED))
    reps = [{c} if c in LATE else {c, next(free)} for c in DIAGONALS]
    remaining = sorted(LATE - set.union(*reps))
    reps.extend({c} for c in remaining[:BASIS-len(reps)])
    return reps


def rows(name):
    assert name == "dependent"
    reps = positions()
    changes = [*reps, set()]
    for i in range(1024-RANK):
        changes.append(set.union(*reps[i:]))
    for support in changes:
        row = [1]*2560
        for j in support:
            row[j] += 1
        yield row


def verify(name):
    reps = positions()
    assert len(set(DIAGONALS)) == 120
    assert len(reps) == BASIS
    assert sum(map(len, reps)) == len(set.union(*reps))
    assert all(s & LATE for s in reps) and LATE - set.union(*reps)
    for t, start in enumerate(OFFSETS):
        for r in range(60):
            k = 60*t+r
            square = [256*x+start+2*j for x in range(r+1) for j in range(r+1)]
            assert square[-1] == 6*DIAGONALS[k]
            assert DIAGONALS[k] in reps[k] and all(x//6 not in reps[k] for x in square[:-1])
    data = list(rows(name))
    assert len(set(map(bytes, data))) == 1024
    assert all(set(row) <= {1, 2} for row in data)
    assert all(sum(row[j] for row in data[:BASIS]) ==
               data[BASIS+1][j] + (BASIS-1)*data[BASIS][j] for j in range(2560))
    assert 2*sum(128**d for d in range(5)) < fixture.Q//2
    print("distinct rows, rank in each factor, combined deficit", len(data), RANK, 2*(1024-RANK))


if __name__ == "__main__":
    fixture.rows = rows
    fixture.verify = verify
    fixture.stage("dependent")
