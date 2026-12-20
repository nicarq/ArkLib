from fractions import Fraction

Q = 2**32 - 99
EARLY = (0, 1, 2, 3, 4, 5, 10, 11)


def price(d):
    return Fraction(Q**128 * 16 ** (2048 + d) + 2 * Q**64 * 256 ** (1024 + d), Q - 1)


def segment(start, size):
    return set(range(start // 2048, (start + size - 1) // 2048 + 1))


def suffix():
    products = [("initial", 256 * 11), ("A", 2048 * 11)]
    products += [(f"B{i}h", 256 * 11) for i in range(8)]
    products += [("Dh", 256 * 11)]
    products += [(f"plane{i}", 2048) for i in range(32)]
    products += [("Dr", 256 * 32)]
    products += [("F128h", 128 * 11), ("H128h", 128 * 11)]
    products += [("F128r", 128 * 32), ("H128r", 128 * 32)]
    products += [("F64h", 64 * 11), ("H64h", 64 * 11)]
    offset = 128 * 2048
    addresses = {}
    for name, size in products:
        addresses[name] = segment(offset, size)
        offset += size
    assert max(addresses["H64h"]) == 194
    for b in range(12):
        columns = {(64 * b + k) // 3 for k in range(64)}
        lows = {(64 * b + k) // 3 for k in range(64) if (64 * b + k) % 3 == 0}
        used = {name for name, seen in addresses.items() if seen & columns}
        recovered = {name for name, seen in addresses.items() if seen <= lows}
        if b in EARLY:
            assert not used
            anchors = []
            for i in range(1024):
                row, j = divmod(16768 + 11 * i, 256)
                if row < 109 and set(range(j, j + 11)) <= lows:
                    anchors.append(i)
            assert anchors
            print(f"early {b} whole signed label {anchors[0]}")
        if b == 6:
            assert used == recovered == {"initial", "A"} | {f"B{i}h" for i in range(7)}
        if b == 7:
            assert used == {"B6h", "B7h", "Dh"} | {f"plane{i}" for i in range(19)}
            assert used - recovered == {"B6h", "plane18"}
        if b in (8, 9):
            assert all(
                name.endswith("r") or name[0] in ("F", "H") or name.startswith("plane")
                for name in used
            )
            if b == 8:
                assert {v for v in used if v.startswith("plane")} == {
                    f"plane{i}" for i in range(17, 32)
                }
        if b not in EARLY:
            print(
                f"block {b} columns {min(columns)}..{max(columns)} reads {','.join(sorted(used))}"
            )


def check_cycles():
    partial = []
    checks = 0
    for b in range(6, 10):
        for a in range(10):
            start = 64 * a
            if b < 8:
                band = range(start, start + 64)
            elif a:
                first = 11 * ((start + 10) // 11)
                band = range(first, first + 33)
            else:
                band = range(33, 64)
            if b >= 8:
                assert min(band) >= 32
                assert len({p // 11 for p in band}) == 3
            assert set(band) <= set(range(start, start + 64))
            slots = {
                p % 11: (64 * b + p - start) // 3
                for p in band
                if (64 * b + p - start) % 3 == 0
            }
            missing = set(range(11)) - slots.keys()
            if missing:
                assert len(missing) == 1
                partial.append((a, b, min(missing)))
            fixed = min(missing, default=0)
            t = (fixed - 4 * fixed) % 11
            r = next(
                m
                for m in range(66, 77)
                if (256 * m - 16768 + 4 * 64 * (b - a)) % 11 == t
            )
            step = {u: (4 * u + t) % 11 for u in range(11)}
            for u, j in slots.items():
                n, v = divmod(256 * r + j - 16768, 11)
                assert v == step[u] and 0 <= n < 1024
            for pivot in {p % 11 for p in band}:
                seeds = []
                reached = set()
                for u in [pivot, *range(11)]:
                    if u in reached:
                        continue
                    seeds.append(u)
                    cycle = []
                    while u not in cycle:
                        cycle.append(u)
                        u = step[u]
                    assert len(cycle) == (1 if u == fixed else 5)
                    reached.update(cycle)
                assert pivot in seeds and fixed in seeds and len(seeds) == 3
                known = set(seeds)
                for _ in range(4):
                    known.update(step[u] for u in list(known) if u in slots)
                assert len(known) == 11
                checks += 1
    assert [(a, b) for a, b, _ in partial] == [(0, 8)]
    print(f"cycle checks {checks}, missing (row,block,residue) {partial}")
    assert {(256 * r - 16768) % 11 for r in range(66, 77)} == set(range(11))


def budget():

    assert price(1493) * 2**4000 < Q**1493
    assert price(1493) * 2 ** (128 + 32 * 255 + 14 * (1493 - 255)) < Q**1493
    assert Q > 2**22
    assert price(1492) ** 2 * 2 ** (250 + 3 * 2048 * 3 + 10 * 256) < Q**2048
    assert price(0) * 2 ** (32000 + 20480) < Q**2048
    assert price(0) ** 2 * 2**250 < Q**2048
    one = Fraction(1, 2**98) + Fraction(1, 2**125)
    transfer = Fraction(251, 250)
    four = 20 * Fraction(1, 2**128) + 40 * one
    point = Fraction(88 + 4 * 15**16, Q**4)
    total = (
        four + 80 * one + point + 10 * Fraction(1, 2**32000) + 13 * Fraction(1, 2**277)
    )
    assert four * transfer * 2**92 < 1
    assert total * transfer * 2**63 < 1
    print("direct d>=1493 <2^-128 each, smaller two-hit <2^-250 each")
    print("selected 40 loss <2^-92, selected 280 loss <2^-63")


if __name__ == "__main__":
    suffix()
    check_cycles()
    budget()
