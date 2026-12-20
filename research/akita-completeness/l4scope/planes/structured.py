"""Structured S3 arrays built from one saved witness. Usage: structured.py constant.bin OUTDIR"""
import array
import sys

ROWS, POS, N = 12, 512, 128
src = array.array("b")
src.frombytes(open(sys.argv[1], "rb").read())
assert len(src) == ROWS * POS * N


def build(rule):
    out = array.array("b", bytes(len(src)))
    for r in range(ROWS):
        for p in range(POS):
            base = (r * POS + p) * N
            for l in range(N):
                out[base + l] = rule(r, p, l, src[base + l])
    assert all(-16 <= v <= 15 for v in out)
    return out


def nearest(v, q, l):
    """Nearest multiple of q, ties alternating with the coefficient index."""
    r = v % q
    low = v - r
    up = low + q if 2 * r > q or (2 * r == q and l % 2) else low
    return up if up <= 15 else low


cases = {
    # every entry divisible by 2, 4, 8, 16: the low digit lives on a coarser lattice
    "even": lambda r, p, l, v: v - v % 2,
    "mult4": lambda r, p, l, v: v - v % 4,
    "mult8": lambda r, p, l, v: v - v % 8,
    "mult16": lambda r, p, l, v: -16 if v % 2 else 0,
    # the same lattices by rounding to nearest, which adds no common offset
    "even0": lambda r, p, l, v: nearest(v, 2, l),
    "mult4c": lambda r, p, l, v: nearest(v, 4, l),
    "mult8c": lambda r, p, l, v: nearest(v, 8, l),
    # a common offset of one on every entry and no lattice
    "offset": lambda r, p, l, v: min(15, v + 1),
    # one row of -16 and nothing else: the low digit is -16 at every coefficient
    "row16": lambda r, p, l, v: -16 if r == 0 else 0,
    # the same row inside the dense witness: the other rows mix it away
    "row16mix": lambda r, p, l, v: -16 if r == 0 else v,
    # all 512 positions equal: the 512 columns of the response coincide
    "repeat": lambda r, p, l, v: src[(r * POS) * N + l],
    # one active row, and one active row with two coefficients per cell
    "onerow": lambda r, p, l, v: v if r == 6 else 0,
    "thin": lambda r, p, l, v: v if r == 6 and l < 2 else 0,
}
for name, rule in cases.items():
    with open("%s/%s.bin" % (sys.argv[2], name), "wb") as f:
        f.write(build(rule).tobytes())
    print(name)
