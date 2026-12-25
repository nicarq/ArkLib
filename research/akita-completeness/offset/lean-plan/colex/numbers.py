"""Exact values behind Colex.lean: the cylinders, the inclusion counts, W* and the 56 largest pi_k."""
from fractions import Fraction as F
from math import comb

def colex(total=2**98, k=31, n=128):
    cyl, fixed, rem, top = [], [], total, n
    for kk in range(k, 0, -1):
        a = max(x for x in range(kk, top) if comb(x, kk) <= rem)
        cyl.append((tuple(fixed), a, kk))
        rem -= comb(a, kk)
        fixed.append(a)
        top = a
        if rem == 0:
            break
    assert rem == 0
    return cyl

CYL = colex()
N = 2**98
count = [sum((comb(a, kk) if k in fx else 0) + (comb(a - 1, kk - 1) if k < a else 0) for fx, a, kk in CYL) for k in range(128)]
assert sum(count) == 31 * N
w = [1 if j % 4 == 0 else 2 for j in range(128)]
ws = [sum(w[j] * count[(j - i) % 128] for j in range(128)) for i in range(128)]
wstar = max(ws)
def report():
    print("cylinders", len(CYL), "threshold set", [a for _, a, _ in CYL] + [0])
    print("W* numerator", wstar, "argmax", ws.index(wstar))
    print("W* =", float(F(wstar, N)), "floor(1e9 W*) =", wstar * 10**9 // N)
    top = sorted(count, reverse=True)
    s56 = sum(top[:56])
    print("tau (56th largest count)", top[55], "sum of 56 largest", s56)
    print("30*256*sum56/N =", float(F(30 * 256 * s56, N)), "floor(1e6 x) =", 30 * 256 * s56 * 10**6 // N)
    print("pi range k<123", float(F(min(count[:123]), N)), float(F(max(count[:123]), N)), "pi_126", float(F(count[126], N)), "pi_127", count[127])


def lean_table():
    rows = ["  " + ", ".join(str(c) for c in count[i:i + 3]) for i in range(0, 128, 3)]
    return "def inclTab : List ℕ := [\n" + ",\n".join(rows) + "]\n"


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "table":
        sys.stdout = open(sys.argv[2], "w")
        print("/-- The values of `inclCount` at positions 0 to 127, written by `colex/numbers.py`. -/")
        print(lean_table(), end="")
    else:
        report()
