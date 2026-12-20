from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path


def powerset(indices):
    for size in range(len(indices) + 1):
        for sub in combinations(sorted(indices), size):
            yield frozenset(sub)


def mask(indices):
    return sum(1 << i for i in indices)


def geometry(I, block, band, ends):
    live = I | ends
    prices = set(range(256))
    for r in live:
        lower = max(0, 8 * r - 4)
        upper = min(64, 8 * r + 4)
        prices.difference_update(range(64 * band + lower, 64 * band + upper))
    assert len(prices) == 256 - 8 * len(I) - 4 * len(ends)
    labels = defaultdict(list)
    for i in range(9):
        for s in range(256):
            x = (8 * block - 124 + i) * 256 + s - 16768
            if x >= 0:
                labels[x // 11].append((i, s))
    pieces = [{} for _ in range(9)]
    for label, slots in labels.items():
        if any(i not in live for i, s in slots):
            continue
        for i, s in slots:
            pieces[i].setdefault(label, []).append(s)
    rows = []
    for i, row in enumerate(pieces):
        costs = sorted(
            sum(s in prices for s in cols) for cols in row.values() if len(cols) == 11
        )
        cases = []
        ends = [lab for lab, cols in row.items() if len(cols) < 11]
        for sub in powerset(ends):
            others = {j for lab in sub for j, s in labels[lab] if j != i}
            width = sum(len(row[lab]) for lab in sub)
            external = sum(s in prices for lab in sub for s in row[lab])
            owned = len(sub) - int(i + 1 in others)
            cuts = {
                j: (len(row[lab]), sum(s in prices for s in row[lab]))
                for lab in sub
                for j, s in labels[lab]
                if j != i
            }
            if i in (0, 8):
                inner = sum(
                    len(row[lab]) for lab in sub if all(j == i for j, s in labels[lab])
                )
            else:
                inner = 0
            core = sum(any(2 <= s <= 253 for s in row[lab]) for lab in sub)
            shared = sum(
                any(j == i + 1 and 2 <= s <= 253 for j, s in labels[lab])
                and any(2 <= s <= 253 for s in row[lab])
                for lab in sub
            )
            cases.append(
                (
                    int(i + 1 in others),
                    int(i - 1 in others),
                    width,
                    external,
                    owned,
                    cuts,
                    inner,
                    core,
                    shared,
                )
            )
        rows.append((costs, cases))
    return rows


def trial(rows, I, a, p, counts, tails, M, B, Y, gain=0, quiet=False):
    q = p - 7 * a - 4 + gain
    H = 8 * len(I) + 4 * ((M & 257).bit_count()) + q

    @cache
    def choices(i, kind, t):
        fee, groups = rows[i]
        result = []
        for r, l, width, out, owned, cuts, inner, core, shared in groups:
            free, discount = cuts.get(i + t, (0, 0))
            cap = (
                256
                if kind in ("end", "marked")
                else 15
                if kind in ("pair", "overlap")
                else p + int(kind != "rest")
            )
            room = (cap - width) // 11
            outside = 256
            if kind in ("ordinary", "rest"):
                outside = q - 1 - out
            if t:
                room = min(room, (H - width + free) // 11)
                outside = min(outside, q - out + discount)
            if kind == "end":
                room = min(room, (p + a + 5 * gain - inner) // 11)
            if room < 0 or outside < 0:
                continue
            number = 0
            for c in fee:
                if number >= room or outside < c:
                    break
                number += 1
                outside -= c
            if kind in ("pair", "overlap"):
                weight = core - (shared if kind == "overlap" else 0)
                for n in range(number + 1):
                    result.append((r, l, weight + n, owned + n))
            else:
                result.append((r, l, 0, owned + number))
        return result

    def check(root, mark, D=None, C=None, dmax=0):
        state = {(0, 0): 0}
        for i in reversed(range(9)):
            if i in (0, 8):
                kind = "end"
            elif i in mark:
                kind = "marked"
            elif D is None:
                kind = "rough"
            elif i in D:
                kind = "overlap" if i + 1 in D else "pair"
            elif quiet:
                kind = "rough"
            elif i in C:
                kind = "ordinary"
            else:
                kind = "rest"
            t = root - i
            new = {}
            for r, l, credits, added in choices(i, kind, t if abs(t) < 2 else 2):
                for k in range(dmax - credits + 1):
                    if (r, k) in state:
                        key = (l, k + credits)
                        new[key] = max(new.get(key, -1), state[r, k] + added)
            state = new
        return max(v for (b, k), v in state.items() if b == 0) >= p

    if quiet:
        tested = 0
        for size in range(3, min(a, 5)):
            for mark in combinations(sorted(I), size):
                for pair in combinations(sorted(I - set(mark)), 2):
                    for i in pair:
                        tested += 1
                        assert not check(i, mark, pair, mark, 1)
        return tested

    @cache
    def first(root, mark):
        return check(root, mark)

    for marker in powerset(I):
        if len(marker) > 2 - gain:
            continue
        roots = {i for i in I if first(i, marker)}
        if len(roots) < 3:
            continue
        counts[1] += 1
        E = marker
        for C in powerset(I):
            if not E <= C:
                continue
            for D in powerset(I - C):
                needed = 2 if M & 257 == 257 else 3
                if len(C | D) < needed or len(D) == 1:
                    continue
                N = I - C - D
                for l in range(len(N) + 1):
                    b = a - l - len(C)
                    if not (0 <= b <= len(D) // 2 and (not D) == (b == 0)):
                        continue
                    chosen = D | E | (N if l else set())
                    poss = roots & (chosen | C)
                    if len(poss) < 3:
                        continue
                    counts[2] += 1
                    ok = {i for i in poss if check(i, marker, D, C, b)}
                    if len(ok) < 3 or min(len(ok & chosen), len(ok & (C | D))) < needed:
                        continue
                    counts[3] += 1
                    tails[gain, a, len(C), len(D), l] += 1
                    assert M == 511
                    if gain:
                        if len(D):
                            assert (B, Y, a, p, E, len(C), len(D), b, l) == (
                                28,
                                0,
                                2,
                                22,
                                C,
                                1,
                                2,
                                1,
                                0,
                            )
                            assert (
                                11 * p
                                > 4 * 8 + 2 * 15 + H + 10 + 2 * (p + a + 5) + 20 + 17
                            )
                        else:
                            assert a == 3 and len(E) == 1 and len(C) == 2 and l == 1
                    else:
                        assert 2 <= len(C) <= a <= 4 and not D and len(E) == 2


def main():
    counts = defaultdict(lambda: [0, 0, 0, 0])
    tails = Counter()
    for I in powerset(range(1, 8)):
        h = len(I)
        if h < 3:
            continue
        for B, Y, ends in product(range(23, 29), range(4), [{0}, {8}, {0, 8}]):
            M = mask(I | ends)
            rows = geometry(I, B, Y, ends)
            for gain in range(len(ends)):
                for a in range(2, h + 1):
                    for p in range(1, 212):
                        q = p - 7 * a - 4 + gain
                        if q < 1:
                            continue
                        H = 8 * h + 4 * len(ends) + q
                        inside = (
                            (p + 1) * (h - 2) + 2 * H
                            if not gain
                            else (p + 1) * (h - 1) + H
                        )
                        if inside + 2 * (p + a + 5 * gain) + 57 < 11 * p:
                            continue
                        counts[gain, h, a][0] += 1
                        trial(rows, I, a, p, counts[gain, h, a], tails, M, B, Y, gain)
    count = 0
    I = frozenset(range(1, 8))
    for B, Y in product(range(23, 29), range(4)):
        rows = geometry(I, B, Y, {0, 8})
        for a in range(4, 7):
            for p in range(7 * a + 5, 212):
                if 11 * p > 4 * (64 + p - 7 * a - 4) + 3 * (p + 1) + 2 * (p + a) + 57:
                    continue
                count += trial(rows, I, a, p, None, None, 511, B, Y, quiet=True)
    survivors = sum(tails.values())
    for line in Path("anchors.log").read_text().splitlines():
        key, *values = line.split()
        nums = tuple(map(int, values))
        if key == "quiet":
            assert nums == (count,)
        elif key == "tail":
            assert tails.pop(nums[:5]) == nums[5]
        elif key == "count":
            assert counts.pop(nums[:3]) == list(nums[3:])
        else:
            raise ValueError(line)
    assert not counts and not tails
    print("all moving-duplicate tests", count)
    print("independent reverse transfer matched", survivors, "final profiles")


if __name__ == "__main__":
    main()
