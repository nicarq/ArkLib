"""Linear structure of opening coordinates: python3 lambdas.py DIR NAME... (exact arithmetic mod q).
For every block with non-pivot labels, express each coordinate as a linear form in the pivot
coordinates of s_0 + rowspace and group coordinates into parallel classes."""
import sys
from pathlib import Path
Q = 4294967197
def transformed(row, k):
    if k == 0: return list(row)
    out = []
    for j in range(128):
        v = 0
        for x in (j-16*k, j+16*k):
            a = row[x % 128]; v += -a if (x < 0 or x >= 128) else a
        out.append(v)
    return out
def rref_forms(rows, piv):
    """Return for every coordinate i the vector (coefficients over pivots) with E_i - s0_i = sum_p l_ip (E_p - s0_p)."""
    rows = [[x % Q for x in r] for r in rows]
    # solve: rows span the space; reduce so that the pivot submatrix is identity
    m = len(rows)
    for c, p in enumerate(piv):
        r = next(t for t in range(c, m) if rows[t][p])
        rows[c], rows[r] = rows[r], rows[c]
        inv = pow(rows[c][p], Q-2, Q)
        rows[c] = [x*inv % Q for x in rows[c]]
        for t in range(m):
            if t != c and rows[t][p]:
                f = rows[t][p]; rows[t] = [(a-f*b) % Q for a, b in zip(rows[t], rows[c])]
    return [[rows[c][i] for c in range(len(piv))] for i in range(128)]
def classes(forms, idx):
    seen = {}
    for i in idx:
        v = forms[i]; lead = next(x for x in v if x); inv = pow(lead, Q-2, Q)
        key = tuple(x*inv % Q for x in v)
        seen.setdefault(key, []).append(i)
    return seen
d = sys.argv[1]
for name in sys.argv[2:]:
    raw = memoryview(Path(f"{d}/{name}.source").read_bytes()).cast("b")
    for b, line in enumerate(Path(f"{d}/{name}.basis").read_text().splitlines()):
        mask, *labels = line.split()
        if "R" not in mask: continue
        block = raw[131072*b:131072*(b+1)]
        s0 = list(block[:128])
        rows = []
        for v in map(int, labels):
            h, k = divmod(v, 4)
            a = transformed(block[128*h:128*(h+1)], k); z = transformed(s0, k)
            rows.append([x-y for x, y in zip(a, z)])
        piv = [i for i, c in enumerate(mask) if c == "P"]
        forms = rref_forms(rows, piv)
        assert all(not any(forms[i]) for i, c in enumerate(mask) if c == "C")
        free = [i for i, c in enumerate(mask) if c in "PR"]
        cl = classes(forms, free)
        sizes = sorted((len(v) for v in cl.values()), reverse=True)
        supp = sorted(sum(1 for x in forms[i] if x) for i in free if mask[i] == "R")
        print(f"{name} block {b}: P {len(piv)} R {mask.count('R')} classes {len(cl)} sizes {sizes[:12]} | R-form support sizes min/med/max {supp[0]}/{supp[len(supp)//2]}/{supp[-1]}")
