"""Maximize the preselection price over all choices of the designated rows."""
from itertools import combinations
import json
from pathlib import Path

from prices140 import BLOCKS, ROOT, UNIT, half_terms, prior, t


def compare(cells, split):
    full = old = new = 0
    for block in range(30):
        actual = []
        replace = []
        half = []
        for row in range(10):
            start = 80*block+8*row
            band, = {t.position(j) for j in range(start,start+8)}
            value = sum(prior.rates(band)[e] for e in cells[start:start+8])
            actual.append(value)
            replace.append(8*prior.moments(band)[0]-value)
            half.append(8*(1+half_terms(band,9000)[0])-value)
        full += sum(actual)
        n = t.SIZES.get(block,0)
        old += sum(sorted(replace,reverse=True)[:n])
        if block in BLOCKS and split:
            new += max(sum(replace[i] for i in group)+max(half[i] for i in range(10) if i not in group)
                       for group in combinations(range(10),n))
        else:
            k = 4 if block in range(23,29) else n
            new += sum(sorted(replace,reverse=True)[:k])
    return full,full+old,full+new


def report():
    source = json.loads(Path("inputs.json").read_text())
    reference = (ROOT/"directl3/images.log").read_text().splitlines()[-6:]
    assert list(source) == [line.split()[0] for line in reference]
    print("prefix, actual, 126 maximum, 132 maximum, 140 maximum")
    for (name,(cells,rows)),line in zip(source.items(),reference,strict=True):
        assert len(list(prior.certificates(name,cells,rows))) == 512
        for j,u,v,w in rows:
            base,width,_,_ = prior.BANDS[t.band(j)]
            assert u-224<=base and w+199<=width and v<=31617
        full,old,new = compare(cells,True)
        assert [full,old] == list(map(int,line.split()[-3:-1]))
        whole = compare(cells,False)[2]
        print(name,full,old,whole,new)
        assert new < 522*UNIT


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
