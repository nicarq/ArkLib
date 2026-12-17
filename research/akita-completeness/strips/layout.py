from pathlib import Path
from itertools import combinations
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"defect"))
from scalar import check, component_rows, t_support
from examples import build, COLS, Q, rank


def pattern(case):
    assert case in {"opposite", "constant", "live", "cross"}
    rows = build("carry")
    for b in range(8):
        for s in range(59, 128):
            rows[128*b+s][0] = -1 if case == "opposite" and b == (s-59)%7 else 1
    if case == "cross":
        for b in range(8):
            rows[b*128+58][0] = 1
        for n in range(2,7):
            for s in range(58):
                rows[128*(n-1)+s][3+(n-2)%4] = 2+pow(s,n,31)
    if case not in {"live","cross"}:
        return COLS, rows
    cols = [*COLS, 61, 86, 128, 171]
    return cols, [row+[row[0]//61 if i%128 < 58 else 0]*4 for i, row in enumerate(rows)]


def words(columns, rows):
    for row in rows:
        data = dict(zip(columns, row, strict=True))
        for page in {k//5 for k in columns}:
            digits = [data.get(5*page+j, 0) for j in range(5)]
            x = sum(v*128**j for j, v in enumerate(digits))
            assert abs(x) <= Q//2
            for v in digits:
                assert (x+64)%128-64 == v
                x = (x-v)//128
            assert x == 0


def expansion(target, options):
    basis = {}
    for i, row in options.items():
        v = list(row)
        w = {i: 1}
        for j in sorted(basis):
            if v[j]:
                pivot, combo = basis[j]
                a = v[j]
                v = [(x-a*y)%Q for x, y in zip(v, pivot, strict=True)]
                for k, t in combo.items():
                    w[k] = (w.get(k, 0)-a*t)%Q
        if any(v):
            j = next(k for k, t in enumerate(v) if t)
            a = pow(v[j], -1, Q)
            basis[j] = [x*a%Q for x in v], {k: t*a%Q for k, t in w.items()}
    v = list(target)
    weights = {}
    for j in sorted(basis):
        pivot, combo = basis[j]
        a = v[j]
        v = [(x-a*y)%Q for x, y in zip(v, pivot, strict=True)]
        for k, t in combo.items():
            weights[k] = (weights.get(k, 0)+a*t)%Q
    if any(v):
        return None
    return {k: t for k, t in weights.items() if t}


def addresses(i):
    return set(range(11*i//8, (11*i+10)//8+1))


def interpolate(columns, rows, k, across=False, first=()):
    assert not first or (not across and len(set(first)) == len(first) == 5 and set(first) <= set(range(1,10)))
    active, bands = component_rows(columns, rows)
    assert k in active and 6*k+5 < 256
    flat = [sum(group, ()) for group in bands]
    occupied = active | set.union(*(t_support(j) for j in active))
    others = {p%256 for j in active for p in range(6*j, 6*j+6) if 256 <= p < 1280}
    if not others.isdisjoint(range(6*k, 6*k+6)):
        return {}
    candidates = {c: [j for j in range(c, 5120//11, 8)
                      if 288 <= 11*j%512 <= 501 and addresses(j).isdisjoint(occupied)]
                  for c in range(8)}
    plan = {}
    order = [*first, *(i for i in range(1,10) if i not in first), 0]
    for a in order:
        start = 512*a+224
        targets = [i for i in range((start+10)//11, (start+64)//11+int(a == 0))
                   if addresses(i).isdisjoint(occupied)]
        for n in range(3 if across and a else 1):
            needed = 5 if a in first else (3+n if a else 6)
            if len(targets) < needed:
                continue
            for extra in combinations(range(a+1, 10), n):
                allowed = {a, *extra, *first}
                if across:
                    allowed.update(plan)
                choices = {}
                for i in targets:
                    helpers = {j: flat[j//8] for j in candidates[i%8] if 11*j//512 in allowed}
                    weights = expansion(flat[i//8], helpers)
                    if weights is not None:
                        choices[i] = weights
                    if len(choices) == needed:
                        break
                if len(choices) == needed:
                    plan[a] = choices
                    break
            if a in plan:
                break
    return plan


def extra_rows(a, choices, resolved):
    return {11*j//512 for weights in choices.values() for j in weights} - {a} - resolved


def validate(columns, rows, k, plan, first=()):
    if first:
        assert len(first) == 5 and set(first) <= set(range(1,10))
        assert set(list(plan)[:5]) == set(first)
    active, bands = component_rows(columns, rows)
    assert set(plan) == set(range(10))
    assert k in active and 6*k+5 < 256
    blocked = set(active)
    for j in active:
        for p in range(6*j, 6*j+6):
            if 256 <= p < 1280:
                assert not 6*k <= p%256 < 6*k+6
            if p < 1280:
                blocked.add(p%256)
    resolved = set()
    for a, choices in plan.items():
        extra = extra_rows(a, choices, resolved)
        start = 512*a+224
        if a in first:
            assert extra <= set(first) and len(choices) >= 5
        elif a == 0:
            assert not extra and set(choices) == set(range(21, 27))
        else:
            assert len(extra) <= 2 and len(choices) >= 3+len(extra)
        resolved.add(a)
        for i, weights in choices.items():
            assert start <= 11*i and (11*i+10 < start+64 or (a,i) == (0,26))
            for j in [i, *weights]:
                assert i%8 == j%8
                for p in range(11*j, 11*j+11):
                    assert p//8 not in blocked
                    if j != i:
                        assert 0 <= p < 5120 and p//512 == 11*j//512 and p%512 >= 288
            for b, row in enumerate(bands[i//8]):
                for t, x in enumerate(row):
                    assert (x-sum(w*bands[j//8][b][t] for j,w in weights.items()))%Q == 0


def sign_rows(columns, rows, k, s):
    active, bands = component_rows(columns, rows)
    assert k in active and 6*k+5 < 256
    assert 59 <= s <= 127 and active.isdisjoint(range(11*s,11*s+11))
    r = next(v for v in bands[s] if any(v))
    neg = tuple(-x for x in r)
    assert neg in bands[s] and all(v in (r, neg) or not any(v) for v in bands[s])
    directions = []
    for j in range(59, 128):
        if not active.isdisjoint(range(11*j,11*j+11)):
            continue
        v = list(zip(*bands[j], strict=True))
        if rank(directions+v) == rank(directions)+1:
            directions.extend(v)
    z = tuple(int(v == neg) for v in bands[s])
    assert rank(directions) == 7 and rank(directions+[z]) == 8
    occupied = active | set.union(*(t_support(j) for j in active))
    for a in range(10):
        assert len({64*a+j for j in range(28,36)} - occupied - set(range(32))) >= 2


GROUP = (1,2,3,4,6)


def grouped(degree=9):
    cols, rows = pattern("cross")
    for n in range(7, degree+1):
        for i in range(58):
            rows[128*((n-1)%8)+i][6-(n-7)%4] = 2+pow(i,n,31)
    words(cols,rows)
    return cols, rows


def controls():
    from copy import deepcopy
    for case in ["opposite", "constant", "live"]:
        cols, rows = pattern(case)
        words(cols, rows)
        dim, _, before = check(cols, rows, 38)
        assert before == {"open": 10}
        if case == "opposite":
            sign_rows(cols, rows, 38, 59)
        plan = interpolate(cols, rows, 38)
        validate(cols, rows, 38, plan)
        assert all(len(v) == 2 for row in plan.values() for v in row.values())
        print(case, "rank", rank(rows), "earlier span", dim, "previously open", before["open"],
              "recovered", len(plan), "target groups", sum(map(len,plan.values())))
    for test in ["wrong weight", "wrong chunk", "wrong row", "occupied", "support", "short"]:
        subset = deepcopy(plan)
        keys = subset[0][21]
        j = min(keys)
        c = list(cols)
        if test == "wrong weight":
            keys[j] += 1
        elif test == "wrong chunk":
            keys[j+1] = keys.pop(j)
        elif test == "wrong row":
            keys[j+64] = keys.pop(j)
        elif test == "occupied":
            c[-1] = 28
        elif test == "support":
            c[-1] = 81
        else:
            del subset[0][26]
        try:
            validate(c, rows, 38, subset)
        except AssertionError:
            continue
        raise AssertionError(test)
    print("all six damaged schedules rejected")
    cols, rows = pattern("opposite")
    for i in range(58):
        rows[128*2+i][3] = 2+i*i%31
    words(cols, rows)
    sign_rows(cols, rows, 38, 59)
    open_rows = 10-len(interpolate(cols, rows, 38))
    assert open_rows > 0
    print("perturbed early bands, interpolation misses", open_rows, "sign test covers ten")
    cols, rows = pattern("cross")
    words(cols,rows)
    _, bands = component_rows(cols, rows)
    assert rank([sum(group,()) for group in bands[:58]]) == 7
    assert len(set(r for group in bands[58:] for r in group)) == 1
    assert check(cols, rows, 38)[2] == {"open": 10}
    assert not interpolate(cols,rows,38)
    plan = interpolate(cols, rows, 38, across=True)
    validate(cols,rows,38,plan)
    resolved = set()
    for a, choices in plan.items():
        print("row", a, "unresolved helpers", sorted(extra_rows(a,choices,resolved)), "chunks", len(choices))
        resolved.add(a)
    bad = {0: plan[0], **plan}
    try:
        validate(cols, rows, 38, bad)
    except AssertionError:
        print("rejected moving row zero ahead of its helpers")
    else:
        raise AssertionError("order")
    for degree in range(7,10):
        cols, rows = grouped(degree)
        _, bands = component_rows(cols, rows)
        dim = rank([sum(group,()) for group in bands[:58]])
        assert dim == degree+1
        assert check(cols, rows, 38)[2] == {"open": 10}
        assert not interpolate(cols,rows,38,across=True)
        plan = interpolate(cols,rows,38,first=GROUP)
        validate(cols,rows,38,plan,first=GROUP)
        assert sum(map(len,plan.values())) == 43
        print("grouped", dim, "matrix directions, ten rows, 43 targets")
    bad = deepcopy(plan)
    bad[1].pop(next(iter(bad[1])))
    try:
        validate(cols,rows,38,bad,first=GROUP)
    except AssertionError:
        print("rejected a group member with four chunks")
    else:
        raise AssertionError("missing group chunk")


if __name__ == "__main__":
    controls()
