from support import *
from functools import cache
from gains import ROOT
import sys

sys.path.insert(0, str(ROOT / "lowcost"))
from singlelow import bias, radical


def large():
    rho = F(2**32, Q)

    def gain(b):
        return floor(14336 - 224 * (F(43, 2) + F(85, 2) * b))

    t0 = gain(radical(bias(1) + F(1, 2**50)))
    t1 = gain(radical(rho**128 * F(1, 2**49)) + F(218, 2**289) + F(1, 2**95))
    t109 = gain(F(1, 85) + F(84, 85) * (rho**14 / 128 + F(1, 2**72)))
    rank = rho**512 * sum(F(1, 4 ** (16 - i)) for i in range(1, 7))
    e1 = gain(F(1, 85) + F(84, 85) * (rho**6 / 8 + rank + F(11, 2 * Q)))
    print("strong gains T0,T1,T109,E1", t0, t1, t109, e1)
    print("E1 six-column failure, T0 raw marginal bias", float(rank), float(bias(1)))
    assert t0 >= 9494 and t1 >= 9519 and t109 >= 9333 and e1 >= 8231
    for slot in range(11):
        for t in range(128):
            indices = [(8 * slot + t // 16, t % 16 * 16 + j) for j in range(16)]
            assert all(0 <= a < 88 and 0 <= b < 256 for a, b in indices)
        assert len({k // 11 for k in range(8 * slot, 8 * slot + 8)}) <= 2
        assert sum(k % 11 == 10 for k in range(8 * slot, 8 * slot + 8)) <= 1


def mask(values):
    return sum(1 << v for v in set(values))


def groups(ps):
    return mask(
        p // 16 for p in ps if p % 16 == 0 and all(p + k in ps for k in range(16))
    )


BASE = groups(base - q1)
CONS = groups(q1)
LOW = groups(t109)
A = mask([15, 18, 21])
assert BASE.bit_count() * 16 == len(base - q1) - 8
assert CONS.bit_count() == 2
allg = (1 << 64) - 1
g52 = 1 << 52
assert all(i in base for i in range(840, 848))


@cache
def gather(f, t0, t1, e1, extra, tag):
    strong1 = t1 | extra
    strong = t0 | strong1 | (LOW if tag else 0)
    left = allg
    n = 0
    for g, val in (
        (strong1, 9519),
        (t0, 9494),
        (LOW if tag else 0, 9333),
        (e1, 8231),
        (f, 6991),
        (A, 1662),
        (BASE, 1474),
        (CONS, 1377),
    ):
        n += 16 * val * (g & left).bit_count()
        left &= ~g
    if left & g52:
        n += 8 * 1474
    return (
        n,
        16 * strong.bit_count(),
        16 * (strong & ~f).bit_count(),
        16 * (e1 & ~strong).bit_count(),
    )


def optimize():
    W = [mask((28 + 8 * r + j) % 64 for j in range(8)) for r in range(110)]
    F0 = [mask((3 * (152 + e + t)) % 64 for t in range(32)) for e in (0, 1)]
    out = []
    for i in range(1024):
        st = 16768 + 11 * i
        e = (6 + i // 128) // 8
        t0 = mask((3 * (st + v)) % 64 for v in range(11))
        rows = {(st + v) // 256 for v in range(11)}
        e1 = mask((2 * r + j) % 64 for r in rows for j in (0, 1))
        t1 = 0
        for j in rows:
            if j < 109:
                t1 |= W[j]
        for tag in (True, False):
            for r in range(60):
                win = t1 | W[r]
                early = 0
                if not tag:
                    win |= W[3] | W[4]
                    early = 1 << 22
                if r < 27:
                    early |= 1 << 22
                elif r < 55:
                    early |= 1 << 23
                out.append((*gather(F0[e], t0, win, e1, early, tag), i, r, tag))
    print("minimum gain tuple", min(out), "least strong cells", min(x[1] for x in out))
    for flag in (True, False):
        print(flag, min(x for x in out if x[-1] == flag))
    val = min(out)[0]
    assert val >= 5215360
    loss = F(1, 2**41) + 2 * F(comb(64, 3), 2**35)
    a1loss = F(1441 * 1442 // 2, 2**29) + F(1, 2**25)
    p0 = 1 - F(32792826, 10**10)
    p1 = 1 - F(15, 10**10)
    raw = 1024 * 14336 - (1 - loss) * val + a1loss * 48 * 1662
    selected = (1024 * 14336 - val + (loss * val + a1loss * 48 * 1662) / p0) / p1
    assert ceil(raw) <= 9464872 and ceil(selected) <= 9464872
    print(
        "A1 first packet defect",
        float(a1loss),
        "selected using conditional L0",
        ceil(selected),
    )
    print(
        "selected pair at base minimum",
        ceil(F(28672 - 6598 - 1377, 1) / p1),
        "selected any pair",
        ceil(F(28672 - 6598, 1) / p1),
    )
    print("selected single F0", ceil(F(14336 - 6598, 1) / p1))
    print(
        "selected worst exception A1 gain",
        float(14336 - (14336 - 1662 * (1 - a1loss / p0)) / p1),
    )
    print(
        "selected ordinary L0 marker gains",
        float(14336 - (14336 - 1474 * (1 - loss / p0)) / p1),
    )
    assert F(14336) - F(14336 * 10**5 - 10, 10**5) / p1 > 0
    print(
        "raw",
        ceil(raw),
        "selected by coarse density",
        ceil(F(1003291, 10**6) * raw),
        "raw per pair",
        float(raw / 512),
    )
    simple = 14336 * 1024 - 6991 * 512 - 408 * 1474 - 16 * 1377
    print("base and F0 raw", simple, "selected", ceil(F(1003291, 10**6) * simple))
    print(
        "raw pair weak/strong",
        28672 - 6598,
        28672 - 6598 - 1377,
        "selected",
        ceil(F(1003291, 10**6) * (28672 - 6598)),
        ceil(F(1003291, 10**6) * (28672 - 6598 - 1377)),
    )


if __name__ == "__main__":
    large()
    optimize()
