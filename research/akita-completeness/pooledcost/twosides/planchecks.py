from functools import cache
from gains import ROOT
import sys

sys.path.insert(0, str(ROOT / "pooledcost"))
from cover import available, height, windows, free


def sig(i):
    return windows(height(i)) | available(i) | ({14} if height(i) <= 95 else set())


def busy(rows):
    b = {11 * (i % 128) + j for i in rows for j in range(11)}
    d = {(11 * i + j) // 8 for i in rows for j in range(11)}
    return b | d


F_TRIPLES = {
    b: [
        3 * c - 64 * b
        for c in range(153, 184)
        if 64 * b <= 3 * c and 3 * c + 2 < 64 * (b + 1)
    ]
    for b in (7, 8)
}


def fzero(rows, outputs=range(4, 10)):
    bd = busy(rows)
    return {
        b: tuple(
            r
            for r in outputs
            if any(
                {64 * r + x + j for j in range(3)}.isdisjoint(bd) for x in F_TRIPLES[b]
            )
        )
        for b in (7, 8)
    }


@cache
def triples(i, b):
    return {
        3 * (j % 256) - 64 * b
        for j in range(16768 + 11 * i, 16768 + 11 * i + 11)
        if 64 * b <= 3 * (j % 256) and 3 * (j % 256) + 2 < 64 * (b + 1)
    }


def outer(i):
    return {b for b in (6, 9) if triples(i, b)}


def supplement(subset, t):
    rs = tuple(range(4, 10))
    busy0 = busy(subset)
    rd = fzero(subset)
    for b in set(t) & {6, 9}:
        rd[b] = tuple(
            r
            for r in rs
            if all(
                any(
                    {64 * r + c + j for j in range(3)}.isdisjoint(busy0)
                    for c in triples(i, b)
                )
                for i in subset
                if triples(i, b)
            )
        )
    extra = tuple((b, x) for b, x in sorted(rd.items()) if x)
    f15 = tuple(r for r in rs if {64 * r + 26, 64 * r + 27}.isdisjoint(busy0))
    if 14 not in t:
        assert all(height(i) >= 96 and i // 128 >= 5 for i in subset)
        f15 = tuple(sorted(set(f15) | set(free(subset))))
        f29 = tuple(r for r in rs if {64 * r + 12, 64 * r + 13}.isdisjoint(busy0))
        if f29:
            extra += ((29, f29),)
    if f15:
        extra += ((15, f15),)
    return extra
