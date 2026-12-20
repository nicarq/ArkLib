from collections import Counter

from groups import coarse, extensions, last_cost, pack, start


def touches(rec, A):
    cells = [rec.H if i in A else 0 for i in range(9)]
    stage = [int(i not in A) for i in range(9)]
    return min(rec.p, pack(rec.layout.rows, cells, stage))


def retained(rec, bases):
    fixed = set()
    while True:
        R = {
            A: M
            for A in bases
            if not (A & fixed)
            and rec.known(A, fixed=fixed)
            and (M := list(extensions(rec, A, fixed=fixed)))
        }
        if not R:
            return R, fixed
        more = rec.I - set().union(*R)
        if more == fixed:
            return R, fixed
        fixed = more


def singleton_caps(rec, R):
    placed = set().union(*(T for ranges in R.values() for T in ranges))
    ranks = {A: touches(rec, A) for A in R}
    return {
        j: max(r + (r + last_cost(rec, j, A)) // 10 for A, r in ranks.items())
        for j in rec.I - placed
    }


def search(a, m):
    c = Counter()
    for rec, bases in coarse(9, 2, a, m):
        c["profiles"] += 1
        if not start(rec, bases):
            continue
        c["maximal"] += 1
        assert all(not start(rec, rec.bases(g)) for g in range(max(0, rec.floor), a))
        R, fixed = retained(rec, bases)
        if not R:
            continue
        values = singleton_caps(rec, R)
        if not rec.fits(
            ((fixed, rec.p),) + tuple(({j}, cost) for j, cost in values.items())
        ):
            continue
        c["joint"] += 1
        print(
            "before final order",
            rec.pos,
            sorted(fixed),
            sorted(values.items()),
            flush=True,
        )
        early = ((fixed, rec.p),) + tuple(({j}, cost) for j, cost in values.items())
        if not any(rec.fits(early, ((rec.I - fixed - A, rec.p + a),)) for A in R):
            continue
        c["left"] += 1
        print(
            "survivor",
            rec.pos,
            sorted(values.items()),
            sorted(set().union(*R)),
            flush=True,
        )
    print(a, m, dict(c), flush=True)
    return c["left"]


if __name__ == "__main__":
    assert not search(2, 4)
