from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from math import comb

BLOCKS = (0, 1, 2, 3, 4, 5, 10, 11)
Q = 2**32-99


def groups(n):
    return (8*n+10)//11


def entropy(h):
    return 256*(24*h-groups(h))


@dataclass(frozen=True, order=True)
class Piece:
    slots: int
    readable: int

    def loss(self):
        g = groups(self.slots)
        return 256*min(32*g, 3*(11*g-8*self.readable))


def window(b):
    planes = defaultdict(set)
    for k in range(1024*b, 1024*(b+1)):
        planes[k//48].add(k//16 % 3)
    assert len(planes) == 22
    assert set(planes).isdisjoint(range(128, 195))
    assert min(len(s) for s in planes.values() if 0 in s) == (1, 2, 3)[b % 3]
    cells = defaultdict(list)
    for k in range(16768, 28032):
        if k % 256 in planes:
            cells[(k-16768)//11].append(k)
    rows = defaultdict(list)
    for i, block in cells.items():
        r = block[0]//256
        assert all(k//256 == r for k in block)
        visible = [k for k in block if 0 in planes[k % 256]]
        for u in (block, visible):
            offsets = [(k-16768) % 11 for k in u]
            assert offsets in (list(range(len(u))), list(range(11-len(u), 11)))
            native = {z//11 for x in offsets for z in range(8*x, 8*(x+1))}
            assert len(native) == groups(len(u))
            assert i in range(1024)
        rows[r].append(Piece(len(block), len(visible)))
    assert len(rows) == 44
    return tuple(sorted(tuple(sorted(row)) for row in rows.values()))


@cache
def list_bits(rank):
    if rank == 0:
        return 0
    g = rank//2
    both = comb(rank+126, 127)
    single = comb(g+62, 63) if g else 0
    assert 8*(g+63) <= 4*(rank+127) and single <= both
    return 4*(rank+127)+both.bit_length()+4


def possible(rows, h):
    pool = [z for row in rows for z in row if z.readable <= h]
    m = sum(any(0 < z.readable <= h for z in row) for row in rows)
    upper = 256*sum(groups(z.slots) for z in pool)
    extra = 64*sum(z.slots < 11 for z in pool)
    loss = sum(z.loss() for z in pool)
    rich = [z.loss() for z in pool if z.readable >= 8]
    saved = sum(rich)-max(rich, default=0)
    return m, upper, extra, loss, saved


def alternatives(d, k, h, bounds):
    m, _, extra, loss, saved = bounds
    target = list_bits((d+extra)//k)+130
    if entropy(h) >= 2*target+1:
        return "one"
    if d*32-loss >= m*target+1:
        return "all"
    if (h == 10 and 2*entropy(8) >= 3*target+1
            and d*32-loss+saved >= m*target+1):
        return "pair"
    return "missing"


def intervals(rows, h, k):
    bounds = possible(rows, h)
    _, upper, extra, _, _ = bounds
    d = 0
    runs = []
    while d <= upper:
        end = min(upper, d+k-1-(d+extra) % k)
        assert (d+extra)//k == (end+extra)//k
        label = alternatives(d, k, h, bounds)
        if not runs or runs[-1][0] != label:
            runs.append((label, d))
        d = end+1
    return runs


def report():
    assert comb(128, 31).bit_length() == 99
    assert 2*190464*99 < Q
    for b in BLOCKS:
        assert window(b) == window(0 if b % 3 == 0 else 1)
    for b, k in ((0, 8), (1, 9)):
        rows = window(b)
        edge = sum(x.readable == 0 for row in rows for x in row)
        assert edge <= 4 and 10-max(0, 2*edge-1) >= 11-k
        print("blocks", *(i for i in BLOCKS if window(i) == rows), "retain", 11-k)
        print("h masks max_rank added_rank lost_bits saved_bits rule@first_rank")
        for h in range(1, 12):
            bounds = possible(rows, h)
            runs = intervals(rows, h, k)
            assert not any(rule == "missing" for rule, _ in runs)
            print(h, *bounds, *(f"{rule}@{start}" for rule, start in runs))
        assert any(rule == "missing" for h in range(1, 12)
                   for rule, _ in intervals(rows, h, k-1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the estimates.")
    report()
