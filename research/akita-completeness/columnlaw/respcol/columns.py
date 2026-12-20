"""Cells of each physical L3 column by source block, and certified counts."""
from collections import Counter, defaultdict

RESP0, RESP1 = (0, 3), (1, 2, 4, 5, 10, 11)
T1P, E1F, T1F, NEVER = tuple(range(23, 29)), (12, 13), tuple(range(16, 23)), (6, 7, 8, 9, 14, 15, 29)


def kind(b):
    for name, group in (("R", RESP0+RESP1), ("T", T1P), ("E", E1F), ("F", T1F), ("N", NEVER)):
        if b in group:
            return name


def columns():
    col = defaultdict(list)
    for u in range(300):
        for d in range(8):
            col[(240+8*u+d) % 512].append((u//10, u % 10))
    assert len(col) == 512 and sum(map(len, col.values())) == 2400
    return col


def report():
    col = columns()
    types = Counter()
    images = defaultdict(lambda: defaultdict(set))
    for j, cells in col.items():
        rows = [a for _, a in cells]
        assert len(set(rows)) == len(rows) and len({a % 2 for a in rows}) == 1
        key = "".join(sorted(kind(b) for b, _ in cells))
        types[key] += 1
        for b, a in cells:
            images[key][b].add(a)
    keep = {**{b: 3 for b in RESP0+T1P}, **{b: 2 for b in RESP1}}
    conj = {**{b: 4 for b in RESP0+RESP1}, **{b: 3 for b in T1P}}
    print("letters: R response block, T T1 block 23-28, E block 12-13, F block 16-22, N never covered")
    print("type columns R_cells T_cells guaranteed_P_cells_archive guaranteed_with_4_response_rows all_P_cells")
    tot = [0]*5
    for key, n in sorted(types.items()):
        r = 8*sum(len(v) for b, v in images[key].items() if kind(b) == "R")
        t = 8*sum(len(v) for b, v in images[key].items() if kind(b) == "T")
        low = 8*sum(max(0, len(v)-(10-keep[b])) for b, v in images[key].items() if b in keep)
        mid = 8*sum(max(0, len(v)-(10-conj[b])) for b, v in images[key].items() if b in keep)
        print(key, n, r, t, low, mid, r+t)
        tot = [x+y for x, y in zip(tot, (n, r, t, low, mid))]
    print("sum", *tot, tot[1]+tot[2])
    print("whole blocks: archive", 8*sum(keep.values()), "with 4 rows in every response block", 8*sum(conj.values()))
    both = Counter()
    for j, cells in col.items():
        resp = sorted(b for b, _ in cells if kind(b) == "R")
        both[(len(resp), sum(kind(b) == "E" for b, _ in cells))] += 1
    print("columns by (response cells, block 12-13 cells):", dict(sorted(both.items())))
    pairs = Counter(tuple(sorted(b for b, _ in cells if kind(b) in "RE")) for cells in col.values())
    print("response and 12-13 blocks sharing a column:", dict(sorted(pairs.items())))


if __name__ == "__main__":
    report()
