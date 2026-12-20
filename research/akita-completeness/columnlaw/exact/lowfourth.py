"""Low-digit fourth moment from the modulo-4 subset sums of lowmod4.cpp (exact.md, section 3).

    low_fourth_mod4(mod4_row, par_row) -> integer q with E X^4 <= q

mod4_row: one output line of lowmod4 (r, active, 14 sums scaled by 10^12).
par_row:  the pair's line of NAME.par (powers/parity.cpp); only R_{d,292} is used.

X^4 is expanded over four slots (row, frequency kappa in 1..7 on the row's parity grid).
Slots on the same row add their frequencies; a row has class 0, odd, 2 or 4 according to that
sum modulo 8. Tuples with every class 0 give the independent uniform value, at most
3 (420 W2)^2 (powers/argument.md). Every other tuple is charged its coefficient mass times
  * R(no, n2) when some row has class odd or 2 (rows of class 4 and 0 are then free),
  * W^d R_{d,292} of the archive when the d rows of nonzero class all have class 4.
A row holding m slots has weight w^m <= 2^(m-1) w. `error` sums this over the 15 set
partitions of the four slots and all class assignments.
"""
from itertools import product
from math import comb

import numpy as np

W, W2 = 448, 832
WPOW = {1: 448, 2: 832, 3: 1600, 4: 3136}
SCALE = 10**12
CLASSES = ("0", "o", "2", "4")
MARGIN = 1+1e-9


def grid_coefficients(p):
    z = 2*np.arange(8)+p
    x = ((z+8) % 16)-8
    f = x*x-22+p
    c = np.array([(f*np.exp(-2j*np.pi*k*z/16)).sum()/8 for k in range(8)])
    assert abs(c[0]) < 1e-12
    return np.abs(c)


def class_of(total):
    t = total % 8
    return "0" if t == 0 else "o" if t % 2 else "4" if t == 4 else "2"


def masses():
    """mu[m][c] >= max over the two parity grids of the sum of prod |c(kappa_j)| over
    (kappa_1..kappa_m) in {1..7}^m whose sum has class c."""
    out = {m: dict.fromkeys(CLASSES, 0.0) for m in range(1, 5)}
    for p in (0, 1):
        c = grid_coefficients(p)
        dist = np.zeros(8)
        dist[0] = 1.0
        for m in range(1, 5):
            new = np.zeros(8)
            for t in range(8):
                for k in range(1, 8):
                    new[(t+k) % 8] += dist[t]*c[k]
            dist = new
            got = dict.fromkeys(CLASSES, 0.0)
            for t in range(8):
                got[class_of(t)] += dist[t]
            for cl in CLASSES:
                out[m][cl] = max(out[m][cl], got[cl]*MARGIN)
    return out


MU = masses()
assert MU[1]["0"] == 0 and MU[2]["0"] <= 420.001 and MU[1]["o"] <= 32.001 and MU[1]["2"] <= 8.001


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]]+part
        for i in range(len(part)):
            yield part[:i]+[[first]+part[i]]+part[i+1:]


PARTITIONS = [sorted(len(b) for b in p) for p in set_partitions([0, 1, 2, 3])]
assert len(PARTITIONS) == 15


def error(r_mod4, r_four):
    """r_mod4[(no, n2)] and r_four[d] are the subset sums (floats); returns the error bound."""
    total = 0.0
    for sizes in PARTITIONS:
        for classes in product(CLASSES, repeat=len(sizes)):
            if all(c == "0" for c in classes):
                continue
            term = 1.0
            no = n2 = n4 = 0
            for m, c in zip(sizes, classes):
                no += c == "o"
                n2 += c == "2"
                n4 += c == "4"
            for m, c in zip(sizes, classes):
                if c == "0" or (c == "4" and no+n2):
                    term *= WPOW[m]*MU[m][c]
                else:
                    term *= 2**(m-1)*MU[m][c]
            term *= r_mod4[(no, n2)] if no+n2 else r_four[n4]
            total += term
    return total*MARGIN


ORDER = [(no, d-no) for d in range(1, 5) for no in range(d, -1, -1)]


def parse_mod4(line):
    v = [int(x) for x in line.split()]
    assert len(v) == 16
    return v[0], {key: x/SCALE for key, x in zip(ORDER, v[2:])}


def low_fourth_mod4(mod4_line, par_row):
    r, sums = parse_mod4(mod4_line)
    assert par_row[0] == r
    four = {d: W**d*par_row[2*d+1]/SCALE for d in range(1, 5)}
    return 3*(420*W2)**2+int(error(sums, four))+1


def completeness_check():
    """With every attenuation equal to 1 the charged mass must cover all of (W m_p)^4."""
    w = [1 if t % 4 == 0 else 2 for t in range(128)]*2
    e = [1.0, 0, 0, 0, 0]
    for x in w:
        for d in range(4, 0, -1):
            e[d] += x*e[d-1]
    fact = [1, 1, 2, 6, 24]
    ordered = {d: fact[d]*e[d] for d in range(1, 5)}
    sums = {key: ordered[sum(key)] for key in ORDER}
    main = 0.0
    for sizes in PARTITIONS:
        term = 1.0
        for m in sizes:
            term *= WPOW[m]*MU[m]["0"]
        main += term
    covered = main+error(sums, ordered)
    need = max((W*grid_coefficients(p)[1:].sum())**4 for p in (0, 1))
    return covered, need


if __name__ == "__main__":
    for m in range(1, 5):
        print("mu", m, {c: round(v, 3) for c, v in MU[m].items()})
    covered, need = completeness_check()
    print("mass charged with no attenuation %.6e, total mass (W m)^4 %.6e" % (covered, need))
    assert covered >= need
