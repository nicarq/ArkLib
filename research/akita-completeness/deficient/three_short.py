from collections import Counter
from functools import cache
from itertools import combinations

from thin import pack, prepared
from two_short import capacity, profiles

INS = frozenset(range(1, 8))
ENDS = frozenset((0, 8))
EMPTY = frozenset()


def subsets(items, k):
    return map(frozenset, combinations(sorted(items), k))


class Record:
    def __init__(self, rows, o, p):
        self.rows = rows
        self.o = o
        self.p = p
        self.H = 64 + o
        t = (self.H + 20) // 11
        self.special = t + 1 + (t + 21) // 10

    def fits(
        self,
        end,
        ordinary=EMPTY,
        later=EMPTY,
        cap=None,
        late2=EMPTY,
        cap2=None,
        marked=None,
        fixed=None,
    ):
        caps = [end] + [self.H] * 7 + [end]
        stage = [3] + [0] * 7 + [3]
        for i in ordinary:
            caps[i] = self.p + int(i != fixed)
        for i in later:
            caps[i] = cap
            stage[i] = 1
        for i in late2:
            caps[i] = cap2
            stage[i] = 2
        if marked is not None:
            caps[marked] = self.special
            stage[marked] = 4
        return pack(self.rows, caps, stage) >= self.p

    def increment(self, stats):
        p = self.p
        if p - self.o >= 46:
            assert not self.fits(p + 10, marked=0)
        if p - self.o < 50 or not self.fits(p + 6):
            return
        assert p - self.o == 50
        stats["two endpoint projections all high"] += 1
        for i in INS:
            assert not self.fits(p + 6, {i})
            assert not self.fits(p + 6, late2={i}, cap2=self.special)

    def rich(self, c, stats, last, prefix):
        o, p = self.o, self.p
        delta = p - o - 43 - 4 * c
        end = p + 1 + 4 * c
        if delta < 0 or not self.fits(end):
            return
        stats["coarse", c] += 1
        good = [EMPTY]
        for i in INS:
            good.extend([s | {i} for s in good if self.fits(end, s | {i})])
        assert all(len(s) <= 3 - c for s in good)
        if any(len(s) == 3 - c for s in good):
            assert delta == 0
        for j in ENDS:
            if self.fits(end, marked=j):
                assert c == 0
                for i in INS:
                    assert not self.fits(end, {i}, marked=j)

        def fixed(k):
            G = INS - {k}

            def possible(g):
                budget = delta + g - 5
                if budget < 0:
                    return EMPTY
                choices = []
                for A in subsets(G, g):
                    if not self.fits(end, {k}, G - A, p + g, fixed=k):
                        continue
                    for B in subsets(A, min(budget, g)):
                        if self.fits(
                            end, {k}, A - B, p + 8 + g - 4 * c, G - A, p + g, fixed=k
                        ):
                            choices.append(G - A)
                            break
                return choices

            support = set().union(*possible(5))
            if not support:
                return
            assert not c
            stats["fixed initial"] += 1
            for t in range(1, len(support) + 1):
                for T in subsets(support, t):
                    R = G - T
                    for M in [EMPTY, *subsets(G, 1), *subsets(G, 2)]:
                        ordinary = R - M
                        if t >= 5 and len(T - M) >= 4:
                            ordinary |= T - M
                        if not self.fits(end, {k} | ordinary, fixed=k):
                            continue
                        if len(M) == 2 and any(
                            not self.fits(end, {k} | ordinary, {i}, p + 8, fixed=k)
                            for i in M & R
                        ):
                            continue
                        stats["fixed last"] += 1
                        assert len(T) == 4 and M == R and delta == 2
                        assert not possible(3) and not possible(4)
                        assert all(not self.fits(end, {k, i}, fixed=k) for i in M)

        for i in INS:
            if frozenset((i,)) in good:
                stats["fixed checks"] += 1
                fixed(i)
            if not self.fits(end, late2={i}, cap2=self.special):
                continue
            assert c == 0
            stats["local pairs"] += 1
            possible = 0
            for j in INS - {i}:
                assert not self.fits(end, {j}, late2={i}, cap2=self.special)
                possible += self.fits(
                    end, later={j}, cap=p + 5, late2={i}, cap2=self.special
                )
            assert possible <= 2

        @cache
        def basis_after(held, g, low):
            return self.fits(end, low, later=INS - held, cap=p + g)

        for low in good:
            if len(low) != 2:
                continue
            if not any(basis_after(A | low, 5, low) for A in subsets(INS, 5)):
                continue
            stats["inactive pairs"] += 1
            for g in range(max(1, 5 - delta), 5):
                possible = sum(
                    basis_after(A | low, g, low) for A in subsets(INS - low, g)
                )
                if possible:
                    assert c == 0 and g == 4 and possible <= 2

        for low in good:
            pure = {i for i in INS - low if self.fits(end, low, later={i}, cap=p + 8)}
            for d in (3, 4):
                if len(low) < 7 - d - 2 - c:
                    continue
                for D in subsets(INS, d):
                    if len(D & low) > 4 - d:
                        continue
                    R = INS - D
                    exceptional = R - low
                    if len(exceptional) > 2 + c:
                        continue
                    if len(exceptional) == 2 + c and not exceptional <= pure:
                        continue
                    needed = 4 if d == 4 else 2 if low & D else 3
                    if (
                        sum(basis_after((INS - J) | low, 5, low) for J in subsets(D, 2))
                        < needed
                    ):
                        continue
                    for g in range(max(1, 5 - delta), 9 - d):
                        if not c and g == 8 - d:
                            continue
                        if not any(
                            all(basis_after(A | {i} | low, g, low) for i in D - low)
                            for A in subsets(R, g - 1)
                        ):
                            continue
                        last.append((prefix, c, sorted(low), sorted(D), g))
                        assert c and len(exceptional) == 3 and g == 8 - d


def check():
    counters = Counter()
    last = []
    for b in range(23, 29):
        for band in range(4):
            table = profiles(set(range(9)), b, band)
            for o in range((9 * 64 + 17 - 11 * 43) // 2 + 1):
                H = 64 + o
                upper = min((9 * H + 17) // 11, capacity(table, o, H, H, 0, 0, 7, 0))
                tab = prepared(table, o)
                upper = min(upper, pack(tab, [H] * 9, [0] * 9))
                counters["layouts"] += 1
                for p in range(43 + o, upper + 1):
                    counters["p"] += 1
                    rec = Record(tab, o, p)
                    rec.increment(counters)
                    for c in (0, 1):
                        rec.rich(c, counters, last, (b, band, o, p))
    print(counters)
    print("last records", len(last))
    for case in last:
        print(case)
    print("all rank-two-dependency cases require the final common coloop comparison")


if __name__ == "__main__":
    check()
