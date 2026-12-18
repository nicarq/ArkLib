from hashlib import shake_256, sha256
from pathlib import Path
from subprocess import check_output
from itertools import chain

Q = 4294967197
STARTS = (0, 4, 5, 6, 7)
STRIP = [*range(13, 40), *range(45, 72), *range(77, 103), *range(108, 128)]
ALL = list(range(60))


def pattern():
    return [int(x) for c in shake_256(b"akita").digest(320) for x in format(c, "08b")]


def selector(r, i):
    return divmod(128*r+i, 3)


def region(a):
    return [i for i in STRIP if (2*i)//64 != a or (2*i)%64 < 14 or (2*i)%64 >= 53]


def active():
    return {selector(r, i)[0] for r in ALL for i in STRIP}


def eliminate(vectors, limit):
    pivots = {}
    extra = []
    for row in vectors:
        v = row[:]
        for j in range(limit):
            if v[j]%Q == 0:
                continue
            if j not in pivots:
                a = pow(v[j], -1, Q)
                pivots[j] = [x*a%Q for x in v]
                break
            v = [(x-v[j]*y)%Q for x, y in zip(v, pivots[j], strict=True)]
        else:
            extra.append(v[limit:])
    return len(pivots), extra


def equations(bits, indices, slots, period):
    forms = []
    for i in slots:
        nuisance = [int(j == i%period) for j in range(period)]
        nuisance += [int(j == i%3) for j in range(3)]
        terms = [0]*(3*len(indices))
        for z, r in enumerate(indices):
            c, t = selector(r, i)
            terms[t*len(indices)+z] = bits[c]
        forms.append(nuisance+terms)
    rank, reduced = eliminate(forms, period+3)
    assert len(reduced)+rank == len(slots)
    return reduced


def jobs():
    for a in range(4):
        yield f"repair {a}", ALL, region(a), 11, 10
    for s in STARTS:
        yield f"moment {s}", list(range(s, s+56, 4)), STRIP, 88, 5
    yield "complete", ALL, list(range(2, 128)), 44, 7


def large_rank(rows, n, degree, exe="./rank"):
    assert rows and all(len(row) == 3*n for row in rows)
    text = " ".join(map(str, chain([len(rows), n, degree], *rows)))
    actual, width = map(int, check_output([exe], input=text, text=True).split())
    assert width == n*(degree+1)*(degree+2)//2
    return actual, width


def unused(bits):
    rows = []
    for r in ALL:
        row = []
        for i in range(110, 128):
            c, t = selector(r, i)
            row.append(bits[c] if t == 0 else 0)
        rows.append(row)
    rank, _ = eliminate(rows, 18)
    assert rank == 18
    print("Unused positions, rank before the three-periodic contribution", rank)


def run():
    bits = pattern()
    keep = active()
    assert len(keep) == 2160
    assert all(selector(r, i)[0] in keep for r in ALL for i in range(110, 128))
    fixed = "".join(str(b) if c in keep else "*" for c,b in enumerate(bits))
    assert {fixed[c] for c in range(43, 170)} >= {"0", "1"}
    assert set(fixed[1408:]) == {"0", "1", "*"} and fixed[1408:].count("*") == 180
    for r in ALL:
        assert {fixed[c] for c in range(2560) if 256*r <= 6*c and 6*c+5 < 256*(r+1)} >= {"0", "1"}
    for d in range(1, 1281):
        assert any(bits[i] != bits[i+d] and i in keep and i+d in keep for i in range(2560-d))
    for data, name in ((fixed, "partial"), ("".join(map(str, bits)), "complete")):
        print(name, data.count("0"), data.count("1"), data.count("*"), sha256(data.encode()).hexdigest())
        Path(name+".txt").write_text(data+"\n")
    unused(bits)
    for name, rows, slots, period, degree in jobs():
        forms = equations(bits, rows, slots, period)
        rank, width = large_rank(forms, len(rows), degree)
        print(name, "positions, equations, degree, rank, width", len(slots), len(forms), degree, rank, width,
              flush=True)
        assert rank == width
    bad = equations([1]*2560, list(range(14)), STRIP, 88)
    assert all(all(x == 0 for x in v) for v in bad)
    assert large_rank(bad, 14, 2) == (0,84)
    print("Constant selector control has zero rank.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    run()
