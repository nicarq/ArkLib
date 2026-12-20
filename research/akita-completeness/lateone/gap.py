from collections import Counter
from copy import copy
from functools import lru_cache

from edge import cut
from groups import coarse, extensions, projected, start
from groups import pack as transfer
from rankone import ALL, ENDS, ROWS, layout, missing, pack
from tails import geometries


@lru_cache(None)
def physical(block, band):
    return layout(ALL, block, band)


def trial(rec, B, T, anchor=None, shaped=False):
    assert rec.mode in (0, 1) and len(T) == rec.m
    data = physical(*rec.pos[1:3])
    order = [0 if i in B else 1 if i in T else 2 for i in ROWS]
    caps = [rec.H if i in B else rec.p + len(B) if i in T else 0 for i in ROWS]
    q = rec.o - 1
    if shaped:
        assert anchor is None and not rec.c
        prefix = transfer(rec.layout.rows, caps, order)
    else:
        prefix = pack(data, rec.o, order, caps, T, anchor, q)
    r = min(rec.p, prefix)
    for j in ALL - T:
        if rec.c and j in ENDS:
            caps[j] = rec.p + rec.a - 1
            continue
        x = r + (len(T) if rec.c else 2)
        lost = cut(rec, j, T) if shaped else missing(data, j, T, rec.o)
        caps[j] = min(rec.p + 1, x + (x + lost) // 10)
    if shaped:
        return transfer(rec.layout.rows, caps, order) >= rec.p
    return pack(data, rec.o, order, caps, ALL, anchor, q) >= rec.p


def projected_lists(rec, bases):
    lists = {}
    for B in bases:
        for T in extensions(rec, B):
            lists.setdefault(T, []).append(B)
    return lists


def shapes(rec, full, moving, counts):
    assert rec.pos[1] >= 24 and rec.pos[2] in (0, 3) and rec.o < 11
    counts["exterior profiles"] += 1
    for _, rows in geometries(rec):
        counts["shapes"] += 1
        case = copy(rec)
        case.layout = copy(rec.layout)
        case.layout.rows = rows
        for T in moving:

            def feasible(B, case=case, T=T):
                return (
                    case.known(B)
                    and projected(case, B, T)
                    and trial(case, B, T, shaped=True)
                )

            if any(feasible(A) for A in full[T]):
                counts["shaped frozen extensions"] += 1
                assert not any(feasible(B) for B in moving[T]), case.pos


def require(rec, left, right, counts):
    full = projected_lists(rec, left)
    moving = projected_lists(rec, right)
    joint = full.keys() & moving.keys()
    if rec.c:
        assert all(len(T) == rec.m for T in joint)
        fixed = rec.I - frozenset().union(*joint)
        allowed = rec.bases(rec.a - 1, fixed=fixed)
        if not allowed:
            counts["fixed exclusions"] += 1
            return
        anchors = {
            i
            for T in joint
            for B in moving[T]
            if B in allowed and projected(rec, B, T, fixed=fixed)
            for i in B
            if trial(rec, B, T, i)
        }
        counts["remaining anchor counts", len(anchors)] += 1
        assert len(anchors) < 2
        return
    pairs, smaller = {}, {}
    for T in joint:
        if len(T) < rec.m:
            continue
        eligible = [A for A in full[T] if trial(rec, A, T)]
        if not eligible:
            continue
        pairs[T] = eligible
        options = [B for B in moving[T] if any(trial(rec, B, T, i) for i in B)]
        if options:
            smaller[T] = options
    if not smaller:
        counts["no joint maximum"] += 1
        return
    shapes(rec, pairs, smaller, counts)


def search(a):
    counts = Counter()
    for rec, larger in coarse(9, 2, a, a + 1):
        if rec.floor <= 2:
            continue
        counts["profiles"] += 1
        if not start(rec, larger):
            continue
        counts["larger"] += 1
        for f in range(2, rec.floor):
            lower = rec.bases(f)
            if not start(rec, lower):
                continue
            assert f == a - 1 and rec.floor == a and rec.mode in (0, 1)
            counts["mode", rec.mode] += 1
            require(rec, larger, lower, counts)
    print("rank", a, dict(counts), flush=True)
    assert counts["mode", 0] == (31 if a == 3 else 135)
    assert counts["mode", 1] == (0 if a == 3 else 31)


if __name__ == "__main__":
    search(3)
    search(4)
