from dataclasses import replace
from fractions import Fraction as F
from math import ceil

from local_cost import DY, M, P, env, from_capture, pooled, single, split, upper
from stress import guarded, universal


def base_and_margin(rows, profile, base, bins=256):
    intervals = split(1)
    refs = tuple(replace(r, y=base, rad=17 * env.root_upper(28672)) for r in rows)
    ps = tuple(t * (DY // P) for pair in intervals for t in pair)
    V = sum(r.weight for r in refs)
    score = [-30 * V * p for p in ps]
    budget = 0
    data = []
    for r in refs:
        m, first, fees = upper(r, profile, intervals)
        budget += r.weight * m
        score = [a + b for a, b in zip(score, fees)]
        data.append((first, fees))
    for i in range(0, 240, 8):
        sub = pooled(tuple(first for first, _ in data[i : i + 8]), intervals, bins)
        score = [a + b for a, b in zip(score, sub)]
    limit = (1480 * V - budget) * 50 * DY // M
    return (
        refs,
        tuple(data),
        tuple(limit - t for t in score),
        (max(score) * F(M, 50 * DY) + budget) / V,
    )


def changes(fixed, cap, profile):
    intervals = split(1)
    refs, data, reserve, base = fixed
    out = []
    for r, (first, orig) in zip(refs, data):
        assert cap >= r.y
        _, second, fee = upper(replace(r, y=cap), profile, intervals)
        if r.band < 2:
            before = single(first, intervals)
            after = single(second, intervals)
            assert all(x <= y for x, y in zip(before, after))
            fee = tuple(a + y - x for a, x, y in zip(fee, before, after))
        out.append(tuple(max(x - y, 0) for x, y in zip(fee, orig)))
    return out


def arbitrary_count(fixed, cap, profile):
    reserve = fixed[2]
    if min(reserve) < 0:
        return -1
    out = changes(fixed, cap, profile)
    answer = 512
    for budget, deltas in zip(reserve, zip(*out)):
        for i, v in enumerate(sorted(deltas, reverse=True)):
            if i >= answer:
                break
            budget -= v
            if budget < 0:
                answer = i
                break
    return answer


if __name__ == "__main__":
    targets = (22000, 23500, 25000, 28000, 32000, 40000, 57344)
    print("admissible count at any positions for upper Y values", *targets)
    for n in (6, 17, 56):
        seen = from_capture(n, 0)
        for name, f, p, t in (
            ("inverse", lambda x: x, "inverse", 19264),
            ("T1", guarded, 1200, 19264),
            ("unrestricted", universal, 1200, 18400),
        ):
            fixed = base_and_margin(tuple(map(f, seen)), p, t)
            print(
                n,
                name,
                t,
                ceil(1000 * fixed[-1]),
                *(arbitrary_count(fixed, h, p) for h in targets),
                flush=True,
            )
            upper.cache_clear()
