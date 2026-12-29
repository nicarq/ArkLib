import itertools
import sys
from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path

from drawrange import EACH
from highpair import records, score
from open8 import GROUP
from ordinary174 import FIXED, HALF, MAX_PLANE, RESP
from rawface import eta, q
from rawsix import C as RAW
from spectralbill import up
from tier174 import amount as old
from tier174 import extrema, region, selected, setup

assert __debug__


@cache
def hist(n):
    a = [1]
    for i in range(n):
        w = 1 if i % 4 == 0 else 2
        b = [0] * (len(a) + 64 * w)
        for j, h in enumerate(a):
            for k in range(-8, 8):
                b[j + w * k * k] += h
        a = b
    assert sum(a) == 2 ** (n * 4)
    return a


@cache
def bins(n, ts=4):
    h = hist(n)
    M = max(h)
    mode = h.index(M)
    score = [
        0 if i <= mode else ((M**ts // v**ts).bit_length() - 1 if v else 4 * n * ts)
        for i, v in enumerate(h)
    ]
    counts = [0] * (max(score) + 1)
    upper = [0] * len(counts)
    for i, x in enumerate(score):
        counts[x] += h[i]
        if h[i]:
            upper[x] = i
    for i in range(1, len(upper)):
        upper[i] = max(upper[i - 1], upper[i])
    return counts, upper


@cache
def cut(n, bits, ts=4):
    cnt, r = bins(n, ts)
    total = sum(cnt)
    b = [1]
    k = ts * (bits + 64)
    for _ in range(8):
        u = [0] * min(k, len(cnt) + len(b) - 1)
        for i, v in enumerate(cnt):
            if not v:
                continue
            for j in range(min(len(b), len(u) - i)):
                u[i + j] += v * b[j]
        b = u
    m = total**8
    for s, z in enumerate(b):
        m -= z
        if m * 2**bits <= total**8:
            return s, r[: min(len(r), s + 1)]
    raise ValueError


def chain(seq):
    h = []
    for x, y in seq:
        if h and h[-1][0] == x:
            if h[-1][1] >= y:
                continue
            h.pop()
        if h and h[-1][1] >= y:
            continue
        while len(h) > 1:
            a, b = h[-2]
            c, d = h[-1]
            if (y - d) * (c - a) < (d - b) * (x - c):
                break
            h.pop()
        h.append((x, y))
    assert h[0][0] == 0
    return h[0][1], [(y - v, x - u) for (u, v), (x, y) in itertools.pairwise(h)]


def parts(items):
    y = 0
    h = []
    for v, p in items:
        y += v
        h.extend(p)
    assert all(0 < d < 2**32 for _, d in h)
    return y, sorted(h, key=lambda s: (s[0] << 64) // s[1], reverse=True)


@cache
def cap(opened, S, ts=4):
    c = []
    B = 0
    for enabled, n, b, w in ((4 * opened, 32, 178, 2), (2 * S, 64, 166, 3)):
        if not enabled:
            continue
        k, r = cut(n, b, ts)
        c += [chain((j * w, E) for j, E in enumerate(r))] * enabled
        B += w * k * enabled
    z, segments = parts(c)
    assert z > 0
    upper = (GROUP[0] if opened else 0) + HALF[0] * S
    scale = 1000
    spans = [(0, up(z, 50))]
    val = 0

    x = spans[-1][1] * 50 + 1
    for d, k in segments:
        while x <= min(upper, z + d):
            cost = val + (x - z) * k * scale // d
            if cost > B * scale:
                break
            spans.append((cost, up(x, 50)))
            x += 50
        z += d
        val += k * scale
        if val > B * scale or x > upper:
            break
    return B * scale, spans


@cache
def leg(opened, S, reg, n, q):
    price = setup(reg)[1]
    return chain((s, price(n, q + v)) for s, v in cap(opened, S)[1])


def cost(opened, S, reg, n, vec):
    b, _spans = cap(opened, S)
    v, h = parts(leg(opened, S, reg, n, up(x, 50)) for x in vec)
    for dy, k in h:
        if b <= k:
            return v + up(dy * b, k)
        b -= k
        v += dy
    return v


def amount(e, g, z, mask, openings):
    n = sum(i in FIXED or 0 <= a < 8 for i, a in zip(g, mask, strict=True))
    hidden = sum(a >= 8 for a in mask)
    opened = z in openings and openings[z] == GROUP
    if z in openings and not opened and any(openings[z]):
        return old(e, g, z, mask, openings)
    if not opened and not hidden:
        return old(e, g, z, mask, openings)
    kept = [i for i, a in zip(g, mask, strict=True) if a < 0 and i not in FIXED]
    base = [
        sum(e[j:3072:512])
        + 224 * (80 <= j < 272)
        + MAX_PLANE * (j < 240 and z not in openings)
        + sum(e[3312 + 8 * i + j % 8] for i in kept)
        for j in range(8 * z, 8 * z + 8)
    ]
    return min(old(e, g, z, mask, openings), cost(opened, hidden, region(z), n, base))


def costs():
    open_rows = 120 * (Q(65**2, q**8) + Q(2 * 256 * factorial(8), 2**178) * eta**32)
    fourth = Q(76, 2**150) + 2 * 8 * 12 * 256 * eta**64 * Q(1, 2**166)
    late = Q(1, 2**150) + 48 * eta**64 * Q(1, 2**166)
    high = Q(512, 2**160)
    auxiliaries = (late + fourth + high) * 2**136
    openings = open_rows * 2**136 + Q(1, 1024) + Q(1, 512)
    assert auxiliaries < Q(5, 1000) and openings < Q(4, 1000)
    assert Q(975, 1000) + Q(9, 1000) + Q(1, 128) <= Q(992, 1000)
    print("scaled charges", float(auxiliaries), float(openings))
    return auxiliaries, openings


def verify():
    costs()
    assert cut(32, 178)[0] == 755 and cut(64, 166)[0] == 710
    for n, b in ((32, 178), (64, 166)):
        cnt, r = bins(n)
        assert sum(cnt) == 16 ** (8 * (n // 8))
        assert all(0 < y <= n * 112 for y in r) and r == sorted(r)
        assert (sum(cnt) ** 8).bit_length() == 32 * n + 1
    for opening in (0, 1):
        for secondary in range(4):
            if not opening + secondary:
                continue
            b, h = cap(opening, secondary)
            assert h == sorted(h) and h[-1][0] <= b
            assert h[-1][1] <= up(GROUP[0] * opening + HALF[0] * secondary, 50)
    triples = {10 * r + i for r in RESP for i in range(3)}
    fourth = {10 * r + 3 for r in RESP}
    late = {10 * r + i for r in range(23, 29) for i in range(3 + int(r == 23))}
    e = [700 + (j * 773) % 5700 for j in range(5904)]
    op = {i: GROUP for i in range(30)}
    low, high = extrema(e, op, EACH, amount)
    target = selected(e, op, triples, fourth, late, EACH, amount)
    assert low <= target <= high
    assert target <= selected(e, op, triples, fourth, late, EACH)
    hidden = FIXED | triples | fourth | late
    assert len(hidden) == 177
    for p in hidden:
        e[3312 + 8 * p : 3320 + 8 * p] = [0] * 8
    e[3072:3312] = [0] * 240
    assert target == selected(e, op, triples, fourth, late, EACH, amount)
    print("synthetic", float(low), float(target), float(high))


def report(rows):
    data = []
    for _, e, v, op in rows:
        a, b = extrema(e, op, EACH, amount)
        c = score(e, v, op, price=amount)
        e = e.copy()
        e[2:1536:3] = v
        e[1538:3072:3] = [0] * 512
        data.append((a, b, c, *extrema(e, op, EACH, amount)))
    for label, r in zip(
        ("177 min", "177 max", "145 high", "177 high min", "177 high max"),
        zip(*data, strict=True),
        strict=True,
    ):
        print(label, float(max(r)), sum(x <= Q(39, 40) for x in r), len(r))


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        report(
            records(
                *(Path(p).resolve() for p in sys.argv[1:4]),
                map(Path, sys.argv[4:]),
                raw=RAW,
            )
        )
