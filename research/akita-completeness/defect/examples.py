from hashlib import sha256
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"planes"))
from root import Q, rank, shell_index
from addresses import band, t_support

COLS = [38, *range(228, 234)]


def head(s):
    first = []
    for i in range(7):
        row = [61, 1+s, *([1]*5)]
        if i:
            row[i] += 1
        first.append([(-1)**i * v for v in row])
    return first + [[sum(col) for col in zip(*first)]]


def later(s, case):
    selected = (s-59) % 7
    if case == "mixed":
        return [1+int(i == selected) for i in range(7)]+[8]
    return [8 if i == selected else 1 for i in range(8)]


def check_word(row):
    for page in {k//5 for k in COLS}:
        x = sum(v*128**(k%5) for k, v in zip(COLS, row, strict=True) if k//5 == page)
        assert abs(x) < Q//2
        for j in range(5):
            val = dict(zip(COLS, row)).get(5*page+j, 0)
            assert (x+64)%128-64 == val
            x = (x-val)//128
        assert x == 0


def build(case):
    early = [head(s) for s in range(58)]
    assert all(rank(a) == 7 and len(set(map(tuple, a))) == 8 for a in early)
    assert len({tuple(map(tuple,a)) for a in early}) == len(early)
    directions = [later(s, case) for s in range(59, 128)]
    assert rank(directions) == 7
    assert rank(directions+[[int(i == 0) for i in range(8)]]) == 8
    assert all(rank(directions+list(zip(*a))) == (7 if case == "mixed" else 8) for a in early)
    data = [early[s][b] if s < 58 else [later(s, case)[b]]+[0]*6
            for b in range(8) for s in range(128)]
    for row in data:
        check_word(row)
    assert rank(data) == 7
    assert rank([data[b*128+s] for b in range(8) for s in range(59, 128)]) == 1
    assert set.union(*(t_support(j) for j in COLS)) == set(COLS[1:])
    for a in range(10):
        for j in set(band(a, 0)) | ({36, 37} if a == 0 else set()):
            assert j not in COLS
            s = j//11
            assert rank([data[b*128+s] for b in range(8)]) == 7
            assert all(any(data[b*128+t] != data[b*128+s] for b in range(8))
                       for t in range(58, 128) if 640 <= 11*t+j%11 <= 1407)
    return data


def stage(case):
    assert case in {"mixed", "carry"}
    data = build(case)
    entries = [f"{i} {k} {v}\n" for i, row in enumerate(data)
               for k, v in zip(COLS, row, strict=True) if v]
    Path("root").write_text("".join(entries))
    code = Path("model/moving/points.hpp")
    assert sha256(code.read_bytes()).hexdigest() == "2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb"
    src = code.read_text()
    for old, new in (("abs(a.s)==1", "(a.s!=0&&-64<=a.s&&a.s<=63)"),
                     ("entries.size()==56", f"entries.size()=={len(entries)}")):
        assert src.count(old) == 1
        src = src.replace(old, new)
    code.write_text(src)
    buf = bytearray(Path("masks").read_bytes())
    mask = memoryview(buf).cast("b")
    for i, row in enumerate(data):
        mask[64*i] = (1 if row[0] > 0 else -1)*abs(mask[64*i])
        shell_index(mask[64*i:64*i+64])
    Path("masks").write_bytes(buf)
    print(case, "58 distinct early bands, root rank 7, later rank 1, full six-slot local rank")
    for name in ("root", "masks"):
        print(name, sha256(Path(name).read_bytes()).hexdigest())


if __name__ == "__main__":
    stage(sys.argv[1])
