import sys
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, comb
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parents[1] / "reference"))
from prices import distribution

if not __debug__:
    raise RuntimeError("Enable assertions.")
data = (BASE.parent / "l3/fourier.txt").read_bytes()
assert (
    sha256(data).hexdigest()
    == "1c2162674cec7ac98cac950381641d6c09b836bb243d2420bed8afc7f3d58360"
)
table = tuple(tuple(map(int, row.split())) for row in data.decode("ascii").splitlines())
q = 2**32 - 99
density = F(q, q - 99 * 1280)
S = 10**9


def moment(en, cap, p):
    law = distribution(table, en, cap - 4816 * en)
    assert sum(w for _, w in law) == 1 << (512 * en)
    return [
        ceil(F(sum(w * v**k for v, w in law), 1 << (512 * en))) for k in range(p + 1)
    ]


def double(a):
    return [
        sum(comb(k, j) * a[j] * a[k - j] for j in range(k + 1)) for k in range(len(a))
    ]


def bound(cap, p):
    cols = [moment(n, cap, p) for n in range(6)]
    c = [max(t) for t in zip(*cols)]
    z = c
    for _ in range(4):
        z = double(z)
    assert z[0] == 1
    k = min(range(1, p + 1), key=lambda k: F(z[k], (16 * S) ** k))
    return z, k, c == cols[-1]


if __name__ == "__main__":
    for H in [45000, 50000, 52000, 52500, 53000, 53100, 53200]:
        z, k, dom = bound(H, 64)
        print(
            H,
            k,
            ceil(10**12 * density * z[k] / (16 * S) ** k),
            ceil(10**12 * density * z[32] / (16 * S) ** 32),
            dom,
            flush=True,
        )
