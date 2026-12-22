from universal import high_active, universal_h
from ratebook import *
from collections import Counter
from layout import band
from importlib.util import spec_from_file_location, module_from_spec

D = 12
LEVELS = [*range(50000, 850001, 50000), 860160]
SLOPES = [5, 6, 7, 8]
TICK = 10**6


def cos_table():
    p = root / "pooledcost/coupled/middle/angles.py"
    spec = spec_from_file_location("trig", p)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.R, module.C


def caps():
    R, C = cos_table()
    limits = [Q(0)] * 3
    all_terms = [Q(0)] * 16
    base = []
    for k in range(8):
        a = [224 * max(min(t, 16 - t) ** 2 - k * k, 0) for t in range(16)]
        p = sum(a) // 16 + abs(sum((-1) ** t * u for t, u in enumerate(a))) // 16
        assert (
            sum(a) % 16 == 0 and sum((-1) ** t * u for t, u in enumerate(a)) % 16 == 0
        )
        base.append(p)
        terms = [
            Q(
                abs(sum(u * C[(16 * h * t) % 256] for t, u in enumerate(a))) + sum(a),
                16 * R,
            )
            for h in range(16)
        ]
        for h in range(1, 16):
            if h != 8:
                all_terms[h] = max(all_terms[h], terms[h] / (224 * (64 - k * k) - p))
        for j in range(3):
            h = 2**j
            z = sum(terms[h :: 2 * h])
            limits[j] = max(limits[j], z / (224 * (64 - k * k) - p))
    coeff = [ceil(x * 10**5) for x in limits]
    assert coeff == [76191, 32433, 14286]
    assert sum(all_terms) < Q(1682, 1000)
    return base, coeff


def allowances():
    rho = Q(2**32, 2**32 - 99)
    q = 2**32 - 99
    e6 = rho**512 * sum(Q(1, 4 ** (16 - j)) for j in range(1, 7))
    p = ceil(10**6 * (rho**6 / 8 + e6 + Q(11, 2 * q)))
    b0 = {
        3: [819172, 757354, 847673],
        4: [573908, 449196, 524346],
        5: [394131, 232865, 352142],
        6: [283047, 117158, 270347],
        7: [220163, 57208, 227627],
        8: [177007, 29076, 203479],
        1: [199532, 41406, 227627],
        2: [p, p, p],
    }
    base, c = caps()
    amounts = {
        k: up(sum(u * v for u, v in zip(row, c)), 10**5) for k, row in b0.items()
    }
    amounts[2] = up(1682 * p, 1000)
    return amounts


def extras():
    base, _ = caps()
    for t in range(1, D + 1):
        h = [
            (224 * j * j, up(TICK * (v * (D - t) + (224 * (64 - j * j)) * t), D))
            for j, v in enumerate(base)
        ]
        yield t, envelope(h + [(14336, 0)])


def emit():
    guide, p = quotes()
    mid = middle4()
    extra = list(extras())
    F = list(paired_inputs())
    F.append((-1, 0, low(-3)))
    hs = [(u, universal_h(u)) for u in LEVELS]
    with open("tensor.in", "w") as f:
        for row in list(guide) + p:
            print(*row, file=f)
        for u, h in hs:
            for lo, hi, m in F:
                for t, z in extra:
                    atoms = combine(mid, h, m, z)
                    print(t, 0, lo, hi, u, len(atoms), file=f)
                    print(*[a for p in atoms for a in p], file=f)
    with open("tensor.in") as f, open("tensor.out", "w") as y:
        subprocess.run(["./sweep"], stdin=f, stdout=y, check=True)
    Path("tensor.in").unlink()


def rows():
    l = defaultdict(list)
    prev = dict(zip(LEVELS, [0] + LEVELS))
    for x in open("tensor.out"):
        t, _, lo, hi, u, s, *v = map(int, x.split())
        if s not in SLOPES:
            continue
        for j, y in enumerate(v):
            l[s, j, lo].append((t - 1, prev[u], y))
    return l


def vertices(series, h):
    u = defaultdict(list)
    for k, p, y in series:
        u[k].append(y - p * h)
    return [max(u[t]) for t in range(D)]


def solve():
    data = rows()
    out = []
    allowance = allowances()
    print("allowances", allowance, flush=True)
    for s, j in product(SLOPES, range(4)):
        for ready in [0, 1]:
            lo = [-1] if ready else list(range(0, 129, 8))
            for h in [0, 400, 800, 1200, 1800, 2500, 3500]:
                e = [vertices(data[s, j, x], h) for x in lo]
                b = max(1, (max(v[-1] for v in e) - min(v[0] for v in e)) // D)
                for price in [0, b // 2, b, 2 * b, 3 * b, 5 * b, 8 * b, 13 * b, 24 * b]:
                    vals = [max(v - price * m for m, v in enumerate(row)) for row in e]
                    for kind in range(1 if ready else 3):
                        if ready:
                            r = vals[0]
                        else:
                            r = dual([u for u in vals for _ in range(8)][:129], kind)
                        out.append([s, j, ready, kind, h, price, r])
            print("verified", s, j, ready, flush=True)
    json.dump(out, open("tensor.json", "w"))


if __name__ == "__main__":
    if sys.argv[1] == "emit":
        emit()
    if sys.argv[1] == "solve":
        solve()
