import sys
import json
from ast import Assign, literal_eval, parse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from pathlib import Path
from gains import ROOT, Q
from direct import placement


def blockset(blocks, rows):
    return {10 * b + r for b in blocks for r in rows}


def all_orig():
    out = set()
    for bs, rs in placement():
        cells = blockset(bs, range(10))
        cells.update(10 * b + r for b, rr in rs for r in rr)
        assert len(cells) == 10 * len(bs) + sum(len(rr) for _, rr in rs)
        out.add(tuple(sorted(cells)))
    return out


def beam(z):
    return set(i // 1024 for i in range(z, z + 128) if i < 29 * 1024)


def direct_layouts():
    clean = set(range(6)) | {10, 11}
    basic = clean | {14} | set(range(23, 29))
    identity = []
    chunks = []
    forbidden = []
    for i in range(1024):
        s = 16768 + 11 * i
        first = s // 256
        parts = beam(15808 + 128 * first)
        if first < 96:
            parts.add(14)
        triples = {}
        for z in range(s, s + 11):
            c = z % 256
            taps = range(48 * c, 48 * c + 48)
            target = {v // 1024 for v in taps}
            if len(target) == 1:
                b = next(iter(target))
                triples.setdefault(b, []).append({(v % 1024) // 16 for v in taps})
                if b != 7 and b != 8:
                    parts.add(b)
        identity.append(parts)
        chunks.append(triples)
        forbidden.append(
            {(88 * (i % 128) + j) // 8 for j in range(88)}
            | {(11 * i + j) // 8 for j in range(11)}
        )

    def code(rows):
        return tuple(sorted(rows))

    for j in range(256, 640):
        blocks = set.intersection(
            *(beam(15808 + 128 * ((6 * j + k) // 256)) for k in range(6))
        )
        yield code(blockset([12, min(blocks)], range(10)))
    late = [(12, 19)] + [(13, b) for b in range(19, 23)]
    for t in combinations(sorted(basic), 6):
        yield code(blockset((12,), range(10)) | blockset(t, range(4, 10)))
    for t in combinations(sorted(basic), 3):
        for base in late:
            yield code(blockset(t + base, range(10)))
    bits = {b: [] for b in (7, 8)}
    for c in range(153, 184):
        indices = range(c * 48, c * 48 + 48)
        if len({j // 1024 for j in indices}) == 1:
            bits[48 * c // 1024].append({(j % 1024) // 16 for j in indices})
    for n in range(1, 6):
        for t in combinations(sorted(basic), n):
            available = [i for i, a in enumerate(identity) if (a - {6, 9}) <= set(t)]
            if set().union(*(identity[i] - {6, 9} for i in available)) != set(t):
                continue
            for extra in (set(), {6}, {9}, {6, 9}, None):
                if extra is None:
                    if n > 2:
                        continue
                    subset = available
                    rates = range(1, 10)
                else:
                    wanted = set(t) | extra
                    subset = [i for i in available if identity[i] <= wanted]
                    if set().union(*(identity[i] for i in subset)) != wanted:
                        continue
                    rates = range(4, 10)
                active = set().union(*(forbidden[i] for i in subset))
                supplement = set()
                for r in rates:
                    banned = {h - 64 * r for h in active if 64 * r <= h < 64 * r + 64}
                    for b in bits:
                        if any(z.isdisjoint(banned) for z in bits[b]):
                            supplement.add(10 * b + r)
                    if extra is None:
                        continue
                    for b in extra:
                        if all(
                            any(z.isdisjoint(banned) for z in chunks[i][b])
                            for i in subset
                            if b in chunks[i]
                        ):
                            supplement.add(10 * b + r)

                    def uses(row):
                        pos = 12288 + 32 * row
                        return {(pos + j) % 1024 // 16 for j in range(32)}

                    if uses(109).isdisjoint(banned) or (
                        14 not in t
                        and all(
                            uses((16768 + 11 * i) // 256).isdisjoint(banned)
                            for i in subset
                        )
                    ):
                        supplement.add(150 + r)
                    if 14 not in t and {j // 16 for j in range(192, 224)}.isdisjoint(
                        banned
                    ):
                        supplement.add(290 + r)
                if extra is None:
                    for base in late:
                        yield code(blockset(t + base, range(10)) | supplement)
                else:
                    yield code(
                        blockset([12], range(10))
                        | blockset(t, range(4, 10))
                        | supplement
                    )


def histogram():
    x = 1 << 520
    half = (
        sum(x ** (a * a) for a in range(-8, 8)) ** 16
        * sum(x ** (2 * a * a) for a in range(-8, 8)) ** 48
    )

    def terms(value, n):
        packed = value.to_bytes(65 * n, "little")
        return [
            int.from_bytes(packed[i : i + 65], "little")
            for i in range(0, len(packed), 65)
        ]

    a, b = terms(half, 7169), terms(half**2, 14337)
    assert sum(a) == 2**256 and sum(b) == 2**512
    assert sum(i * n for i, n in enumerate(b)) == 4816 * 2**512
    return a, b


def pricing():
    halves, grid = histogram()
    _, prices, bands = json.loads(Path(sys.argv[1]).read_text())
    exprs = parse((ROOT / "collective" / "mixture.py").read_text()).body
    (coefs,) = [
        literal_eval(x.value)
        for x in exprs
        if isinstance(x, Assign) and getattr(x.targets[0], "id", "") == "COEFFICIENTS"
    ]
    den = 1000 * 400**4
    r = F(2808871581174123365179, 11092971200000000000)
    shift = r.numerator * den
    gridunit = shift * 2**512
    weight = F(1003291, 10**6) * F(2**32, Q) ** 1280 / gridunit
    bills = {}
    halfcost = []
    for band, p in enumerate(prices):
        a, b, c, d, e = coefs[band]
        v = [
            ((((e * x + 400 * d) * x + 400**2 * c) * x + 400**3 * b) * x + 400**4 * a)
            for x in range(-4816, 9521)
        ]
        fixed = ceil(F(sum(u * n for u, n in zip(p, grid)), 2**512))
        half = ceil(F(sum(u * n for u, n in zip(p[::2], halves)), 2**256))
        poly = ceil(F(sum(u * n for u, n in zip(v, grid)), den * 2**512))
        base = max(poly * den, v[0])
        pointwise = (
            sum(n * max(0, u - base, (z - fixed) * den) for n, u, z in zip(grid, v, p))
            * r.denominator
        )
        carry = (
            sum(n * max(0, u + 1 - half) for u, n in zip(p[::2], halves))
            * r.denominator
            * den
            * 2**256
        )
        halfcost.append(carry)
        m = 4 if band == 1 else 5
        h = sum(n * max(0, 6200 - j) for j, n in enumerate(grid))
        for k in range(1, m + 1):
            t = 4816 * k // m
            slope = p[t + 1] - p[t]
            cap = max(slope * j - m * (p[j // m] - p[0]) for j in range(m * 14336 + 1))
            assert cap >= k * max(slope * j - z + p[0] for j, z in enumerate(p))
            bills[band, k] = (
                6200 * slope * k - cap,
                k * (h * slope * shift + pointwise),
            )
    gap = F(512 * 10**9) - F(3, 5) * 509958579976
    knee = 7726610880 + (F(4, 3) * gap - F(3142984234352237324, 48828125)) / r
    ratio = F(15037, 25000)

    def evaluate(rows):
        assert len(set(rows)) == len(rows)
        c = Counter()
        risk = 0
        for j in rows:
            split = j // 10 in (0, 1, 2, 3, 4, 5, 10, 11)
            for k in range(8):
                pos = (3312 + 8 * j + k) % 512
                c[pos] += 1
                if split:
                    risk += halfcost[bands[pos]]
        cap = 0
        for j, count in c.items():
            budget, payment = bills[bands[j], count]
            cap += budget
            risk += payment
        if 190 in rows:
            risk += (60000000000 - cap) * gridunit
            cap = 60000000000
        assert 3 * r * (512000000000 - ratio * (knee + cap)) >= gap * ratio
        return cap - ceil(risk * weight), cap, ceil(risk * weight)

    names = set(direct_layouts())
    assert names == all_orig()
    print("matched distinct physical row sets", len(names))
    saved = min(map(evaluate, names))
    bill = (
        F(1000, 199)
        / gap
        * (512000000000 - ratio * (knee + saved[0]) + ratio * F(1280 * 201, 200) / r)
    )
    bill += 13 * (F(1, 2**76) + F(1, 2**34))
    print("saving, cap, payment and ceiling ppb", saved, ceil(bill * 10**9))
    assert (
        saved == (3948604377, 6439862408, 2491258031)
        and ceil(bill * 10**9) == 12304657178
    )


if __name__ == "__main__":
    pricing()
