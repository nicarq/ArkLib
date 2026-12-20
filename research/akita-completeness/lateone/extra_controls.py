from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product

import nearfull
from controls import bands, brute, linear_slots
from rankone import ALL, ROWS, layout, pack, profiles


def coverage():
    total = 0
    for h, e in product(range(2, 8), range(3)):
        records = {(z.f, z.g, z.u, z.v, z.p) for z in profiles(h, e, 2, 7)}
        needed = set()
        edges = (0, 10, 17)[e]
        for f, g in product(range(2, h + 1), repeat=2):
            a = min(f, g)
            for u, v in product(range(e + 1), repeat=2):
                rank = 8 * max(f, g) + 4 * max(u, v)
                extra = 4 * (e - max(u, v))
                for p in range(1, 212):
                    if min(p + f + u - 1, p + g + v) < rank:
                        continue
                    width = 8 * h + 4 * e + p + g + v - rank
                    if 11 * p > (h + e) * width + edges:
                        continue
                    first = a * (width + 20)
                    rest = (h - a) * (p + a)
                    end = min(
                        p + f + u + (extra if u else 0), p + g + v + (extra if v else 0)
                    )
                    if 11 * p <= first + rest + e * (end + 10) + edges:
                        needed.add((f, g, u, v, p))
        assert records == needed
        total += len(records)
    print("independent rank profiles", total, flush=True)


def exterior():
    count = 0
    for block in range(24, 29):
        source = linear_slots(ALL, block)
        for mask in range(512):
            rows = {i for i in ROWS if mask >> i & 1}
            pieces = [part for part in source if part.keys() <= rows]
            for band in range(4):
                K = bands(rows, band)
                gaps = []
                for column in range(256):
                    if column in K:
                        continue
                    if not gaps or column != gaps[-1][-1] + 1:
                        gaps.append([])
                    gaps[-1].append(column)
                assert min(map(len, gaps)) >= 4
                seen = set()
                for part in pieces:
                    for slots in part.values():
                        outside = slots - K
                        limit = (
                            3
                            if block == 27
                            and rows == {0, 1, 2, 3, 4, 5, 8}
                            and band == 0
                            else 2
                        )
                        if not 1 <= len(outside) <= limit:
                            continue
                        matches = [
                            (gap[0], edge, len(outside))
                            for gap in gaps
                            for edge, run in enumerate((gap, gap[::-1]))
                            if outside == set(run[: len(outside)])
                        ]
                        assert len(matches) == 1 and matches[0] not in seen
                        seen.add(matches[0])
                        count += 1
    print("verified unique exterior fragments", count, flush=True)


def records():
    counts = Counter()

    @lru_cache(None)
    def independent(block, band, o, phase, caps, anchor, later, stationary):
        expected = brute(
            ALL, block, band, o, phase, caps, ALL, anchor, later, stationary
        )
        data = layout(ALL, block, band)
        assert expected == pack(data, o, phase, caps, ALL, anchor, later, stationary)
        counts["trials"] += 1
        if stationary:
            counts["stationary"] += 1
            counts["remove stationary"] += (
                pack(data, o, phase, caps, ALL, anchor, later) != expected
            )
        if anchor is not None:
            counts["delete anchor"] += (
                pack(data, o, phase, caps, ALL, None, None) != expected
            )
        counts["raise exterior"] += (
            pack(data, o + 11, phase, caps, ALL, anchor, later, stationary) != expected
        )
        return expected

    def check(
        data,
        o,
        phase,
        caps,
        selected=ALL,
        anchor=None,
        later=None,
        stationary=frozenset(),
    ):
        assert selected == ALL
        return independent(
            data.block,
            data.band,
            o,
            tuple(phase),
            tuple(caps),
            anchor,
            later,
            stationary,
        )

    nearfull.pack = check
    trials = Counter()
    for o, p, c in ((6, 49, 0), (6, 51, 0), (7, 54, 1)):
        data = layout(ALL, 28, 0)
        case = (28, 0, o, p)
        fits = nearfull.capacity(data, o, p, 4, c)
        if p == 51:
            nearfull.fixed(fits, p, 4, 5, 0, 2, case, trials)
        else:
            nearfull.varying(fits, p, 4, c, case, trials)
    assert trials["fixed last", 4] == 1
    assert trials["inactive pairs"] and trials["incompatible anchors"]
    assert min(counts.values()) > 0
    print("critical layout direct enumerations", dict(counts), flush=True)


def budget():
    tests = 6 * 10 * 512 * 4 * 9 * 6**9 * 4096
    assert tests < 2**56
    assert Fraction(251, 250) * tests * Fraction(1, 2**137) < Fraction(1, 2**81)
    assert 6 * 10 * 512 * 211 * 11 < 2**27
    assert 6 * 10 * 512 * 4 * 9 * 128 * 8 < 2**36
    print("one-sign comparisons below 2^-81 after early selection", flush=True)


if __name__ == "__main__":
    coverage()
    exterior()
    records()
    budget()
