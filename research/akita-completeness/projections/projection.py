from itertools import combinations

from check import all_masks
from thin import pack, prepared
from two_short import profiles

ALL = frozenset(range(9))
MID = frozenset(range(1, 8))
OUT = ALL - MID
NIL = frozenset()


def choose(s, r):
    return map(frozenset, combinations(sorted(s), r))


class Layout:
    def __init__(self, vals, b, band, o, table):
        self.I = frozenset(vals) & MID
        self.E = frozenset(vals) & OUT
        self.h = len(self.I)
        self.e = len(self.E)
        self.k = 4 * (2 * self.h + self.e)
        self.o = o
        self.H = self.k + o
        self.rows = prepared(table, o)
        self.top = min(
            pack(self.rows, [self.H] * 9, [0] * 9),
            ((self.h + self.e) * self.H + (0, 10, 17)[self.e]) // 11,
        )
        self.pos = (sum(1 << i for i in vals), b, band, o)

    def possible(self, p, stages):
        fees = [self.H] * 9
        order = [0] * 9
        for i, stage in enumerate(stages):
            for S, value in stage:
                for j in S:
                    fees[j] = min(self.H, value)
                    order[j] = i
        return pack(self.rows, fees, order) >= p


def layouts(n, e, floor):
    k = 4 * (2 * n - e)
    m = (0, 10, 17)[e]
    for vals in all_masks(n, e):
        for b in range(23, 29):
            for band in range(4):
                table = profiles(set(vals), b, band)
                for o in range((n * k + m - 11 * floor) // (11 - n) + 1):
                    geom = Layout(vals, b, band, o, table)
                    if geom.top >= floor + o:
                        yield geom


class Case:
    def __init__(self, geom, p, a, m, mode):
        self.layout = geom
        self.a = a
        self.m = m
        self.c = (0, 1, 1, 2)[mode]
        self.u = int(mode >= 2)
        self.duplicate = mode == 2
        self.mode = mode
        self.p = p
        self.H = geom.H
        self.o = geom.o
        self.I = geom.I
        self.E = geom.E
        self.pos = geom.pos + (p, mode)
        self.floor = 8 * m + 4 * self.c - self.u - p + self.o
        t = (self.H + 20) // 11
        self.special = t + 1 + (t + 21) // 10
        self.end = p + (
            1
            if not self.c and self.m - self.a <= 2
            else a + (5 if self.duplicate else self.u)
        )

    def fits(self, *stages, end=None, dup=NIL):
        return self.layout.possible(
            self.p,
            (tuple(stages) or ((),))
            + (
                ((self.E - self.marked(), self.end if end is None else end),),
                ((dup | self.marked(), self.special),),
            ),
        )

    def marked(self):
        return frozenset((0,)) if self.duplicate else NIL

    def known(self, B, ordinary=NIL, fixed=NIL):
        low = ((ordinary, self.p + 1), (fixed, self.p))
        r = len(B)
        late = ((self.I - B - ordinary - fixed, self.p + r),)
        if not self.fits(low, late):
            return False
        extra = 5 if self.duplicate else self.u
        return self.layout.possible(
            self.p,
            (
                low,
                late + ((self.E - self.marked(), self.p + r + extra),),
                ((self.marked(), self.special),),
            ),
        )

    def bases(self, r, ordinary=NIL, fixed=NIL):
        return [B for B in choose(self.I - fixed, r) if self.known(B, ordinary, fixed)]


def coarse(n, e, a, m):
    for geom in layouts(n, e, 8 * m - a):
        for p in range(8 * m - a + geom.o, geom.top + 1):
            for mode in range(2 if e == 1 else 4):
                rec = Case(geom, p, a, m, mode)
                if rec.floor <= a and rec.fits():
                    bases = rec.bases(a)
                    if bases:
                        yield rec, bases
