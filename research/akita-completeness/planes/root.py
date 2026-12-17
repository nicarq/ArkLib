from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"coincident"))
from fixture import shell_index
from addresses import band, b_support, t_support, Q


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(row)
        for i in sorted(pivots):
            row = [(x-row[i]*y) % Q for x, y in zip(row, pivots[i], strict=True)]
        if any(row):
            i = next(i for i, x in enumerate(row) if x)
            pivots[i] = [pow(row[i], -1, Q)*v % Q for v in row]
    return len(pivots)


def entries(i, zone, case):
    group = i//128
    if case == "six":
        row = [61+2*(group%2), *([1]*6)]
        if group >= 2:
            row[min(group, 6)] += 1
    elif case == "five":
        row = [(-1)**group, *([1]*6)]
        if group == 2:
            row[2] += 1
            row[3] += int(zone is not None and zone%2 == 0)
        if 3 <= group <= 5:
            row[1+group] += 1
    else:
        row = [61+2*((i//256)%2), *([1]*6)]
        if group%2:
            row[2] += 1
            if zone is not None:
                row[3+zone%4] += 1
    return row


def rows(case):
    cols = [38, *range(228, 234)]
    local = [{i for i in range(1024) if b_support(i).intersection(band(a, 0))} for a in range(10)]
    assert len(set.union(*local)) == sum(map(len, local))
    assert all(set(cols).isdisjoint(band(a, 0)) for a in range(10))
    assert set.union(*(t_support(k) for k in cols)) == set(cols[1:])
    matrix = []
    for i in range(1024):
        zone = next((a for a, ix in enumerate(local) if i in ix), None)
        row = entries(i, zone, case)
        for h in {k//5 for k in cols}:
            digits = dict(zip(cols, row, strict=True))
            value = sum(digits.get(h*5+j, 0)*128**j for j in range(5))
            assert abs(value) < Q//2
            for j in range(5):
                digit = (value+64)%128-64
                assert digit == digits.get(h*5+j, 0)
                value = (value-digit)//128
            assert value == 0
        matrix.append(row)
    assert rank(matrix) == 7 and rank([x[1:] for x in matrix]) == 6
    for indices in local:
        sub = [matrix[i] for i in indices]
        assert len(sub) in (8, 16)
        if case == "six":
            for r in {i%128 for i in indices}:
                assert rank([matrix[128*g+r] for g in range(8)]) == 7
                assert all(matrix[128*g+r] == matrix[128*g+r+64] for g in range(8))
        elif case == "five":
            assert [rank([x[:n]+x[4:] for x in sub]) for n in (1, 2, 3, 4)] == [4, 5, 6, 6]
            assert rank([x[:3] for x in sub]) < rank(sub)
        else:
            assert [rank([x[:n] for x in sub]) for n in (1, 2, 3, 7)] == [1, 2, 3, 3]
    print("1024 admitted root rows, full rank 7, six occupied slots of rank 6")
    if case == "six":
        print("local rank six even at one address, ten matching setup pairs")
    else:
        print("local rank after exterior zeros", 5 if case == "five" else 2,
              "rank after truncation 2, first digit alone fails in every strip")
    return "".join(f"{i} {k} {x}\n" for i, row in enumerate(matrix)
                   for k, x in zip(cols, row, strict=True))


def stage():
    case = sys.argv[1]
    assert case in {"two", "five", "six"}
    Path("root").write_text(rows(case))
    path = Path("model/moving/points.hpp")
    assert sha256(path.read_bytes()).hexdigest() == "2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb"
    code = path.read_text()
    for old, new in (("abs(a.s)==1", "(abs(a.s)==1||a.s==2||a.s==61||a.s==63)"),
                     ("entries.size()==56", "entries.size()==7168")):
        assert code.count(old) == 1
        code = code.replace(old, new)
    path.write_text(code)
    data = bytearray(Path("masks").read_bytes())
    mask = memoryview(data).cast("b")
    for i in range(1024):
        if case != "five":
            mask[64*i] = abs(mask[64*i])
        shell_index(mask[64*i:64*i+64])
    Path("masks").write_bytes(data)
    for name in ("root", "masks"):
        print(name, sha256(Path(name).read_bytes()).hexdigest())


if __name__ == "__main__":
    stage()
