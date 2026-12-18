from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT),str(ROOT/"quotient")]
from coupled import fixture as staging
from quotient.fixture import labels, STRIPS, ANCHOR


def directions(case):
    if case == "opposite":
        return (1, -1)*4
    return (1, 2)*4


def rows(case):
    if case == "five":
        for b in range(8):
            for s in range(128):
                if s < 3:
                    yield [1-2*((b >> s) & 1)]*2560
                elif s == 3:
                    row = [1 if b < 6 else -1]*2560
                    if b < 6 and b % 3:
                        row[41+b%3] += 1
                    yield row
                else:
                    yield [1 if s < 59 else (-1,1,2)[b%3]]*2560
        return
    slots = labels()
    for i in range(1024):
        b, s = divmod(i, 128)
        if s >= 59:
            row = [0]*5+[directions(case)[b]]*2555
            if case == "independent" and b == 1:
                row[5] += 1
        else:
            row = [1]*2560
            if b >= 3:
                row[:5] = [0]*5
            row[slots[59*b+s]] += 1
        yield row


def stage_query(case):
    points = Path("points")
    data = bytearray(points.read_bytes())
    assert len(data) == 100*16
    if case == "zero":
        data[:16] = (1).to_bytes(16, "little")
    if case == "partial":
        data[:5*16] = bytes(5*16)
        data[11*16:20*16] = bytes(9*16)
    points.write_bytes(data)
    print(case, "point digest", sha256(data).hexdigest())


def validate(case):
    assert case in {"opposite", "zero", "partial", "independent", "five"}
    assert 3*sum(128**i for i in range(5)) < (2**32-99)//2
    if case == "five":
        signatures = set()
        bands = set()
        for i, row in enumerate(rows(case)):
            b, s = divmod(i,128)
            assert set(row) <= {-1,1,2}
            assert all(row[j] == row[1408] for j in ANCHOR)
            assert len(set(row[649:])) == 1
            if s == 0:
                prefix = []
            if s < 3:
                prefix.append(row[0])
            if s == 3:
                bands.add(tuple(prefix))
                early = tuple(row)
            if s == 59:
                signatures.add((early,tuple(row)))
        assert len(bands) == 8 and len(signatures) == 5
        print("five classes on positions 3 and 59, eight global bands")
        stage_query(case)
        return
    slots = set(labels())
    assert all(len(b & slots) == 1 for b in STRIPS)
    assert slots.isdisjoint(range(5))
    for i, row in enumerate(rows(case)):
        assert any(row) and set(row) <= {-1,0,1,2,3}
        assert all(row[j] == row[1408] for j in ANCHOR)
        assert len(set(row[649:])) == 1
        assert row[50] != 0
        if i >= 472:
            assert row[:5] == [0]*5
    if case == "independent":
        assert directions(case)[0]*3-directions(case)[1] == 1
    stage_query(case)


if __name__ == "__main__":
    staging.verify = validate
    staging.rows = rows
    staging.stage(sys.argv[1])
