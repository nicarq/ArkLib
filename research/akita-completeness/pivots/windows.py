from dataclasses import dataclass
from fractions import Fraction
from itertools import chain, product
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
Q = 2**32 - 99
I = 983270775
BLOCKS = range(800, 806)
ROWS = (0, 64, 99, 100, 109)
PIVOTS = (*range(6, 13), *range(15, 21))
T = {15: 0, 23: 64, 27: 99, 28: 100, 29: 109}
MASKS = (comb(128, 31) * 2**31)**5
DENSITY = Fraction(2**32, Q)**2048

@dataclass(frozen=True)
class Window:
    output: int
    source: int
    slots: tuple[int, ...]

    def columns(self):
        return {16*h+j for h in self.slots for j in range(16)}

    def physical(self):
        return {64*self.output+h for h in self.slots}

    def cost(self):
        narrow = self.output == 3 and self.source == 28
        dim = 12 if narrow else 15
        choices = MASKS * (1 if narrow else Q**48)
        loss = 256 * (len(self.columns()) - dim)
        assert loss > 0
        return DENSITY * Fraction(choices, 2**loss)

def tests(extra=False):
    for a in [1, 4, 5, 7, 8, 9]:
        yield Window(a, 29, (5, 6, 7))
        if a != 5:
            yield Window(a, 27, (53, 54, 55))
        yield Window(a, 28, (0, 1))
        for b in [15, 23]:
            yield Window(a, b, (29, 30, 31))
    yield Window(3, 29, (4, 5, 10, 11))
    yield Window(3, 28, (3,))
    if extra:
        for a in (0, 6):
            yield Window(a, 27, (52, 53))
            for b in [15, 23]:
                yield Window(a, b, (34, 35))

def possible_reads():
    a0 = set(range(30))
    b0 = {11*(b%128)+i for b in BLOCKS for i in range(11)}
    d0 = {(11*b+i)//8 for b in BLOCKS for i in range(11)}
    before = a0 | b0 | d0 | set(range(32))
    assert before == set(chain(range(32), range(352, 418), range(1100, 1109)))
    a1 = {6*k+d for k in range(30) for d in range(3)}
    a1.update((16768+11*b+d)%256 for b in BLOCKS for d in range(11))
    a1.update((15360+(11*b+d)//8)%256 for b in BLOCKS for d in range(11))
    a1.update(range(128, 195))
    cuts = [0, 27, 55, 82, 110]
    b1 = {8*(r-lo)+d for lo,hi in zip(cuts,cuts[1:]) for r in ROWS
          if lo <= r < hi for d in range(8)}
    d1 = {2*r+d for r in ROWS for d in range(2)}
    return before, before | a1 | b1 | d1 | set(range(30))

def check_early():
    sys.path.insert(0, str(HERE.parent / "reachability"))
    from forward import geometry
    geometry()
    assert (Q % 8, I*I % Q) == (5, Q-1)
    for n in (128, 256, 2048):
        assert pow(Q, n//2, 2*n) == 1 and pow(Q, n//4, 2*n) != 1
    assert 2*64**2 < Q
    assert 6*64*(31+10*2) < 63*(1+128+128**2)
    assert (comb(64,31)*comb(33,10)*2**41).bit_length()-1 == 128
    assert MASKS < 2**650
    before, _ = possible_reads()
    t0 = [divmod(16768+11*b+d, 256) for b in BLOCKS for d in range(11)]
    assert t0 == [(99,h) for h in range(224,256)] + [(100,h) for h in range(34)]
    e0 = {divmod(15360+(11*b+d)//8, 256) for b in BLOCKS for d in range(11)}
    assert e0 == {(64,h) for h in range(76,85)}
    bit = {128+(50688+2048*d+6*256+j)//2048 for d in range(32) for j in range(256)}
    assert bit == set(range(153,185))
    assert not (before & (bit | {224,33} | {h for _,h in e0}))
    for k in PIVOTS:
        for d in range(3):
            h = 6*k+d
            assert h not in before and h not in {j for _,j in t0+list(e0)}
            assert h not in range(128,195)

def cells(start, width):
    return {divmod(j, 1024) for j in range(start, start+width)}

def available(labels, pivot, opening):
    return {29} | ({27} if min(labels) <= 802 else set()) | (
        {28} if 805 in labels else set()) | ({15} if pivot else set()) | (
        {23} if pivot and opening else set())

def check_supports():
    counts = set()
    for mask, pivot, opening in product(range(1,64), (False,True), (False,True)):
        labels = {b for b in BLOCKS if mask & (1 << (b-800))}
        keep = available(labels, pivot, opening)
        left, right = int(min(labels)<=802), int(805 in labels)
        if left:
            h = 16768+11*min(labels)
            assert h//256 == 99 and h%256 >= 224
        if right:
            assert divmod(16768+11*805+10,256) == (100,33)
        pair = int(pivot)*(1+int(opening))
        count = 7+5*left+7*right+6*pair
        extra = 2*left+2*pair
        assert sum(w.source in keep for w in tests()) == count
        assert sum(w.source in keep for w in tests(True)) == count+extra
        counts.add(count)
    assert (min(counts), max(counts)) == (7,31)

def check_windows():
    _, used = possible_reads()
    e = set.union(*(cells(12288+32*r, 32) for r in ROWS))
    t = {r: cells(15808+128*r, 128) for r in ROWS}
    assert divmod(15808+128*110, 1024) == (29,192)
    assert not (e & set.union(*t.values()))
    assert {r for r,_ in e} == {12,14,15}
    assert {r for r,_ in set.union(*t.values())} == set(T)
    removed = {a: ({29} if a in (0,6) else set()) for a in range(10)}
    for w in tests(True):
        a,b = w.output,w.source
        assert not (w.physical() & used)
        assert b not in removed[a]
        assert all((b,j) in t[T[b]] for j in w.columns())
        if 29 not in removed[a]:
            assert max(w.columns()) < 192
        other = {(r,s) for s,v in t.items() for r,j in v
                 if j in w.columns() and r not in removed[a] and r != b}
        assert other == ({(23,64)} if b == 15 else set())
        if a == 3 and b == 28:
            assert all(j not in w.columns() for r,j in e) and not other
        removed[a].add(b)
    assert len(list(tests())) == 31
    assert sum(w.source != 23 for w in tests()) == 25
    assert len(list(tests(True))) == 37
    assert sum(w.source != 23 for w in tests(True)) == 29

def bounds():
    assert 1000*DENSITY < 1001
    early = 2*Fraction(8**3,Q)**256 + Fraction(1,Q**256)
    rank = 2*sum(w.cost() for w in tests(True))
    assert early < Fraction(1,2**5800)
    assert rank < Fraction(1,2**370)
    assert Fraction(1,Q**2048) <= Fraction(8**3,Q)**256
    assert early+rank < Fraction(1,2**370)
    assert Fraction(1,2**128)+early+rank < Fraction(1,2**127)
    assert Fraction(1,2**128)+early+rank+Fraction(14,Q**4) < Fraction(1,2**124)
    print("early < 2^-5800, rank < 2^-370, fixed point total < 2^-127", file=sys.stderr)
    print("252 support cases, 7 to 31 with all other T2 fixed", file=sys.stderr)

if __name__ == "__main__":
    check_early()
    check_windows()
    check_supports()
    bounds()
    for w in tests(True):
        print(w.output, w.source, *w.slots)
