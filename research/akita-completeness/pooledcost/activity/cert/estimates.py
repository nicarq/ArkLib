import itertools
from collections import Counter
from dataclasses import dataclass
from functools import cache
from math import ceil

from measure import (
    bounded,
    boundpoly,
    clipped,
    late,
    moment_grid,
    rawgroup,
    sizes,
    sos,
    upperpoly,
)
from observations import (
    SPECIAL,
    TAU,
    WEIGHT,
    Marginal,
    carried,
    delta,
    grid,
    icross,
    mixup,
    probabilities,
    pure,
    rr,
    t,
    target,
)
from phases import totalE
from resources_bound import allowance_at

FULL = tuple(range(65, 109))
OMIT_BOTH = (65, 109)
PARTITIONS = (0, 12, 25, 38, 51, 66)
CENTRES = (0, 1750, 2000, 2250)


@dataclass(frozen=True)
class Request:
    late_rows: tuple
    excluded_openings: tuple
    low_bits: int
    high_deficit: int
    mixed_deficit: int

    def check(self):
        if self.high_deficit >= 0:
            assert self.high_deficit <= 44 or self.high_deficit in (101, 102, 103, 104)
            minimum = (
                44 - self.high_deficit
                if self.high_deficit <= 36
                else 10
                if self.high_deficit == 102
                else 8
                if self.high_deficit == 104
                else 13
            )
        else:
            minimum = -self.high_deficit
        from tilt import sparse

        assert minimum >= 6
        if minimum >= 13:
            test = delta(minimum)[0]
        elif minimum % 2 == 0:
            test = sparse(minimum)[0]
        else:
            test = t.root(sparse(minimum - 1)[0] * sparse(minimum + 1)[0], 2, 2**200)
        if self.low_bits == 7009:
            assert minimum >= 7 and test * 2**32 <= 1
        else:
            assert 2**self.low_bits * test <= 1
        assert 1 <= self.mixed_deficit <= 43 or -7 <= self.mixed_deficit <= -1
        assert min(late(self.late_rows)) >= 4
        assert len(set(self.excluded_openings)) == len(self.excluded_openings)
        assert not SPECIAL or 108 in self.excluded_openings
        assert all(65 <= r <= 109 for r in self.excluded_openings)


@cache
def high_carry(rows, omits, b, p):
    weights = Counter()
    for w in range(0, 1024, 64):
        r = (576 + w) // 128 % 8
        n = late(rows)[r]
        e = bounded(64 + w // 32, 1, omits)
        size, total = sizes(64, 2, False)[w // 64]
        assert size >= 35
        weights[n, e] += total
    assert sum(weights.values()) == 2 * WEIGHT
    v = sum(
        total * totalE(Marginal(n, 4, -b), e, 6, "all", (), p, 35)
        for (n, e), total in weights.items()
    )
    return carried.LOW * (grid(6, p, "all") + 16 * rr(v / (2 * WEIGHT)))


@cache
def tail(rows, b, a, p):
    return rr(
        rawgroup(
            lambda n: totalE(Marginal(n, 4, -b), 0, 6, "tail", a, p, 35), 1, False, rows
        )
    )


@cache
def mixed_case(p, deficit, a, v):
    if deficit > 0:
        return mixup(v, p, deficit, a)
    if -deficit <= 7:
        return tuple(
            [0]
            + [
                rr(TAU / p, 2) * pure(v, r) + icross(v, r, -deficit, a) / p
                for r in range(1, 7)
            ]
        )


@cache
def pieces(cfg, p):
    rows, omits, b = cfg.late_rows, cfg.excluded_openings, cfg.low_bits
    pool = []
    for a in (
        (target(2), target(1), ()) if cfg.mixed_deficit < 0 else (target(2), target(1))
    ):
        y, yo = [moment_grid(rows, omits, -b, a, p, o) for o in (False, True)]
        for v in ("main", "all") if -7 <= cfg.mixed_deficit < 0 else ("main",):
            err = mixed_case(p, cfg.mixed_deficit, a, v)
            s = tail(rows, b, a, p) if a else 0
            if v == "main":
                s += grid(6, p, "parity")
            pool.append((v, y, yo, err, s))
    return pool, allowance_at(cfg.high_deficit, p, omits), high_carry(rows, omits, b, p)


@cache
def principal_at(cfg, p, low):
    pool, _high, carry = pieces(cfg, p)
    return (
        min(
            rr(min(upperpoly(sos(c), moments, err, v) for c in CENTRES)) + extra
            for v, y, yo, err, extra in pool
            for moments in (boundpoly(y[low], yo[low]),)
        )
        + carry
    )


def score(cfg, p, low, top):
    value = principal_at(cfg, p, low) + pieces(cfg, p)[1][top]
    return WEIGHT * value**6 / (512 * 10**26)


def integrate(cfg, steps, end=14, limits=PARTITIONS, verbose=False, method=score):
    cfg.check()
    assert limits[0] == 0 and limits[-1] == 66
    values = []
    for low, stop in itertools.pairwise(limits):
        tests = [(p, method(cfg, p, low, stop - 1)) for p in probabilities(steps, end)]
        mu = ceil(tests[0][1] * 10**9)
        fee = ceil(clipped(tests) * 10**9) + 1
        values.append((mu, fee))
        if verbose:
            print("range", low, stop - 1, mu, fee, flush=True)
    result = tuple(map(max, zip(*values)))
    print(
        "case",
        len(cfg.late_rows),
        cfg.excluded_openings,
        cfg.low_bits,
        cfg.high_deficit,
        cfg.mixed_deficit,
        steps,
        *result,
        flush=True,
    )
    for memo in (moment_grid, pieces, principal_at, allowance_at):
        memo.cache_clear()
    return result


def ordinary(d, absent=False, b=63):
    return Request(
        FULL[1:] if absent else FULL, OMIT_BOTH, b, d - 4 * absent, d - 8 * absent
    )


def interior(r, d, end=None, b=63):
    assert 66 <= r <= 108 and 22 <= d <= 43
    assert end is None or (end in (65, 109) and d >= 33)
    rows = tuple(i for i in FULL if (i != r or d <= 23) and i != end)
    return Request(
        rows,
        (r, end) if end else (r,),
        b,
        d - 14 - 3 * bool(end),
        d - 18 - 7 * bool(end),
    )
