import pathlib
from ctypes import CDLL, c_double

lib = CDLL(str(pathlib.Path.cwd() / "liblp.so"))


def simplex(rows, b):
    n, m = len(b), len(rows[0])
    a = (c_double * ((n + 1) * (m + 1)))()
    S = (c_double * m)()
    for i, r in enumerate(rows):
        a[i * (m + 1) : (i + 1) * (m + 1)] = r + [b[i]]
    a[n * (m + 1)] = -1.0
    d = lib.solve(n, m, a, S)
    if d < 0:
        raise RuntimeError(str(d))
    return list(S)
