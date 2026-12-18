from pathlib import Path
import sys

from layout import ANCHORS, Q, compression_indices

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coupled import fixture


def row(name, i):
    if name == "repeat":
        return [(-1,1,2)[(i//128)%3]]*2560
    data = [1]*2560
    if name == "separate":
        data[1408+i] += 1
    elif name == "two":
        data[1408] += int(i%128 >= 59)
    else:
        raise ValueError(name)
    return data


def rows(name):
    for i in range(1024):
        yield row(name,i)


def check(name):
    assert 2*sum(128**j for j in range(5)) < Q//2
    seen = set.union(*(compression_indices(a) for a in range(10)))
    assert not seen.intersection(ANCHORS)
    for i,v in enumerate(rows(name)):
        assert all(x in (-1,1,2) for x in v)
        assert all(x == v[2559] for x in v[:1408])
        if name == "separate":
            assert v[1408:2432] == [1+int(j==i) for j in range(1024)]
        elif name == "two":
            if i in seen:
                assert v[1408] == 1
            if i in ANCHORS:
                assert v[1408] == 2
        elif i in seen:
            assert v == row(name,128*(i//128)+59)
    if name == "two":
        point = Path("points")
        values = bytearray(point.read_bytes())
        values[:16] = (1).to_bytes(16,"little")
        point.write_bytes(values)


if __name__ == "__main__":
    fixture.rows = rows
    fixture.verify = check
    fixture.stage(sys.argv[1])
