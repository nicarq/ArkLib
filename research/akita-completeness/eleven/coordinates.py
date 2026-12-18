from math import gcd
from pathlib import Path

Q = 4294967197


def restrict(basis, evaluate):
    rows = [evaluate(x) for x in basis]
    start = len(basis)
    for k in range(len(rows[0]) if rows else 0):
        keep = next((i for i, r in enumerate(rows) if r[k]), None)
        if keep is None:
            continue
        row, v = rows.pop(keep), basis.pop(keep)
        inverse = pow(row[k], -1, Q)
        for i, r in enumerate(rows):
            if r[k]:
                m = r[k] * inverse % Q
                rows[i] = [(a-m*b)%Q for a, b in zip(r, row)]
                basis[i] = [(a-m*b)%Q for a, b in zip(basis[i], v)]
    assert all(all(z%Q == 0 for z in evaluate(x)) for x in basis)
    return start - len(basis)


def free_variables(periods, slots):
    dim = sum(periods)
    basis = [[int(i == j) for j in range(dim)] for i in range(dim)]
    def values(indices):
        def evaluate(x):
            out = [0]*len(indices)
            offset = 0
            for period in periods:
                for i, j in enumerate(indices):
                    out[i] += x[offset+j%period]
                offset += period
            return [s%Q for s in out]
        return evaluate
    restrict(basis, values(slots))
    return basis, values


def contrast(x, n, start, step, second):
    y = x[n:]
    assert len(y) == 176
    y = [z-w for z, w in zip(y, y[step:]+y[:step])]
    if second:
        y = [z-w for z, w in zip(y, y[n:]+y[:n])]
    orbit = y[start::16]
    assert len(orbit) == 11
    return [(t-u)%Q for t, u in zip(orbit, orbit[1:])]


def verify(line):
    d, a, *steps = line.split()
    n, i = 6*int(d), 64*int(a)
    free = [j for j in range(16, 256) if j < i+14 or j >= i+53]
    target = list(range(i+27, i+47))
    base, get = free_variables([n, 22, 16], free)
    assert restrict(base, get(target)) == 0
    base, get = free_variables([n, 176], free)
    steps = [] if steps == ["-"] else steps
    for item in steps:
        g, s, v, delta = map(int, item.split(","))
        assert 0 <= g < 16 and s in range(22, 176, 22) and v in (0, n)
        loss = restrict(base, lambda x: contrast(x, n, g, s, v))
        assert loss == delta and 1 <= loss <= 3
    assert restrict(base, get(target)) <= 3
    return (int(d), int(a)), len(steps)


def classes(d):
    labels = list(range(2560))
    for r in range(60):
        first, last = (256*r+16)//6, (256*r+255)//6
        for i in range(first+d, last+1):
            labels[i] = labels[i-d]
        packet = [(labels[j//6], j%6) for j in range(256*r+16, 256*r+256)]
        assert packet[6*d:] == packet[:-6*d]
    assert len(set(labels)) == 120+60*d
    return labels


def local_periods(p, allowed):
    maximum = max(allowed)
    for d in allowed:
        n = 6*d
        assert 11*p+n-gcd(11*p,n) <= 240 and p%gcd(11*p,n) == 0 and d%11 != 0
        labels = classes(d)
        tail = set(labels[1408:])
        assert len(tail) >= p
        if d == maximum:
            print(p, d, len(set(labels)), len(tail))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    records = (Path(__file__).parent / "quotient.log").read_text().splitlines()
    checks = [verify(row) for row in records]
    assert [k for k, count in checks] == [(d, a) for d in range(1, 11) for a in range(4)]
    assert sum(count for k, count in checks) == 313
    print("Verified 313 quotient steps in 40 regions on bases of free variables.")
    for p in (1, 2, 4):
        local_periods(p, [d for d in range(1, 22) if d != 11]+[23])
    local_periods(8, list(range(1, 11))+[12, 13])
    local_periods(16, list(range(1, 11)))
