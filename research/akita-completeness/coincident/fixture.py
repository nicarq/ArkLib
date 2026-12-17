from hashlib import sha256
from math import comb
from pathlib import Path


def shell_index(values):
    ones = [i for i, x in enumerate(values) if abs(x) == 1]
    rest = [x for x in values if abs(x) != 1]
    twos = [i for i, x in enumerate(rest) if abs(x) == 2]
    assert (len(ones), len(twos)) == (31, 10)
    assert all(abs(x) <= 2 for x in values)
    rank = lambda s: sum(comb(x, j+1) for j, x in enumerate(s))
    order = rank(ones)+comb(64, 31)*rank(twos)
    signs = sum((x < 0) << j for j, x in enumerate(v for v in values if v))
    index = (order << 41)+signs
    assert index < 2**128
    return index


def stage():
    path = Path("model/moving/points.hpp")
    assert sha256(path.read_bytes()).hexdigest() == "2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb"
    code = path.read_text()
    for before, after in (("abs(a.s)==1", "a.s==1||a.s==2"), ("entries.size()==56", "entries.size()==2")):
        assert code.count(before) == 1
        code = code.replace(before, "("+after+")")
    path.write_text(code)
    Path("root").write_text("14 0 1\n142 0 2\n")
    data = bytearray(Path("masks").read_bytes())
    mask = memoryview(data).cast("b")
    m = list(mask[64*142:64*143])
    pair = [x if abs(x) == 1 else -x for x in m]
    assert shell_index(m) != shell_index(pair)
    for j, x in enumerate(pair):
        mask[14*64+j] = x
        assert -4 <= x+2*m[j] <= 3
    Path("masks").write_bytes(data)
    print("two distinct admitted 128-bit masks, no higher response digit")


if __name__ == "__main__":
    stage()
