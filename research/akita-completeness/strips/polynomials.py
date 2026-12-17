from itertools import product
from pathlib import Path
from random import Random
import sys

Q = 2**32-99


def insert(basis, values, width, q):
    for i in range(width):
        if not values[i]:
            continue
        if i not in basis:
            inverse = pow(values[i], -1, q)
            basis[i] = [inverse*x%q for x in values]
            return None
        a = values[i]
        values = [(x-a*y)%q for x, y in zip(values, basis[i], strict=True)]
    return values[width:]


def shifted(row, count):
    for j in range(count+1):
        yield [0]*j + list(row) + [0]*(count-j)


def rank_times(rows, steps, q):
    size = max(map(degree,rows))+1
    if size == 0:
        return 0
    width = size+steps
    basis = {}
    for row in sorted(rows, key=degree, reverse=True):
        for r in shifted(row[:size], steps):
            insert(basis,r,width,q)
            if len(basis) == width:
                return width
    return len(basis)


def degree(row):
    return next((i for i in reversed(range(len(row))) if row[i]), -1)


def gcd_degree(rows, q):
    g = []
    for row in rows:
        r = list(row)
        while degree(r) >= 0:
            a, b = degree(g), degree(r)
            if a < b:
                g, r = r, g
                continue
            factor = g[a]*pow(r[b], -1, q)
            for i in range(b+1):
                g[i+a-b] = (g[i+a-b]-factor*r[i])%q
        if degree(g) == 0:
            return 0
    return degree(g)


def eliminate(residual, opening):
    basis = {}
    forms = []
    for r,e in zip(residual,opening,strict=True):
        for a,b in zip(shifted(e,7), shifted(r,7), strict=True):
            found = insert(basis, a+b, 263, Q)
            if found is not None:
                forms.append(found)
                break
    assert len(forms) >= 48
    return forms[:48]


def inspect(name, residual, opening):
    forms = eliminate(residual, opening)
    dim = rank_times(forms,0,Q)
    assert dim >= 15
    deficit = 262 - max(map(degree,forms)) + gcd_degree(forms,Q)
    assert deficit < 56
    size = rank_times(forms,248,Q)
    assert size == 511-deficit
    print(name, "first 48 forms rank",dim,"shifted rank",size,"codimension",deficit)


def toy(q,n):
    from itertools import combinations
    nonzero = list(product(range(q),repeat=n))[1:]
    checks=0
    for size in range(1,4):
        for rows in combinations(nonzero,size):
            d = rank_times(rows,0,q)
            steps = n-d
            actual = rank_times(rows,steps,q)
            predicted = max(map(degree,rows))-gcd_degree(rows,q)+steps+1
            assert actual == predicted
            checks += 1
    print("field",q,"width",n,"growth comparisons",checks)


def replay(path):
    data = [[int(x)%Q for x in line.split()] for line in Path(path).read_text().splitlines()]
    assert len(data)==80 and all(len(row)==512 for row in data)
    residual = [v[:256] for v in data]
    opening = [v[256:] for v in data]
    inspect("archived opening",residual,opening)
    r = Random(20261217)
    dense = [[r.randrange(Q) for _ in range(256)] for _ in range(80)]
    inspect("dense opening",residual,dense)
    worst = [[int(8*i==j) for j in range(256)] for i in range(80)]
    assert all(any(row) for row in worst[:32]) and not any(map(any,worst[32:]))
    assert eliminate(residual,worst) == [r+[0]*7 for r in residual[32:]]
    inspect("32 independent shift blocks",residual,worst)
    collapsed = [[0]*256 for _ in range(80)]
    assert rank_times(eliminate(collapsed,dense),0,Q) == 0
    short = [r[:200]+[0]*56 for r in residual]
    forms = eliminate(short, dense)
    assert max(map(degree,forms)) <= 206
    print("zero and degree-deficient controls detected")


if __name__ == "__main__":
    toy(2,5)
    toy(3,3)
    replay(sys.argv[1])
