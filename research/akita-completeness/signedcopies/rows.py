from fractions import Fraction
from itertools import product
from math import ceil, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32 - 99
PERIODS = tuple(p for p in range(1, 41) if p // (p & -p) <= 9)


def leading():
    labels = []
    for r in range(66, 109):
        row = []
        for j in range(256):
            i, u = divmod(r * 256 + j - 16768, 11)
            assert 0 <= i < 1024
            row.append((i % 256, u))
        if r >= 77:
            assert row == labels[r - 77]
        labels.append(row)
    indices = []
    for j in range(256):
        positions = [r for r in range(11) if labels[r][j][1] == 0]
        assert len(positions) == 1
        indices.extend(positions)
    assert len(set(indices[:11])) == 11
    assert all(r == indices[j % 11] for j, r in enumerate(indices))
    tests = 0
    for p in PERIODS:
        n = 6 * p
        assert n + 11 <= 256 and gcd(n, 11) == 1
        for omitted in range(11):
            roots = {omitted}
            for _ in range(10):
                added = False
                for j in range(11):
                    endpoints = {indices[j], indices[j + n]}
                    if len(endpoints & roots) == 1:
                        roots.update(endpoints)
                        added = True
                        break
                assert added
            assert roots == set(range(11))
            tests += 1
    assert tests == 220
    pieces = 2 * ((Q + 7) // 8 + 2)
    assert 2 * 11 * 10 * pieces**256 * 2**504 < Q**256
    print(tests, "paths of ten pivots, exceptional mass < 2^-504")


def placements():
    for j in range(512):
        sets = []
        for d in range(3):
            r = 171 * (j - d) % 512
            rows = [
                (1024 * b + v - 15808) // 128
                for b in range(24, 29)
                for v in (r, r + 512)
            ]
            assert min(rows) >= 66 and max(rows) <= 108
            assert len({x % 11 for x in rows}) == 10
            assert rows == list(range(rows[0], rows[0] + 40, 4))
            sets.append(rows)
        assert any(
            len(
                {
                    sets[i][k] % 11
                    for i, k in product(range(2), (2 * a, 2 * a + 1, 2 * b, 2 * b + 1))
                }
            )
            == 8
            for a in range(5)
            for b in range(a + 1, 5)
        )
    for c in range(256):
        copies = [set() for _ in range(11)]
        for r in range(65, 110):
            i, u = divmod(r * 256 + c - 16768, 11)
            if 0 <= i < 1024:
                copies[u].add(i)
        for v in copies:
            assert len(v) == 4 and len({i % 256 for i in v}) == 1
    print("512 placements, all 256 earlier cells keep one sign per slot")


def prices():
    response = (ROOT / "fewlanes/replay.log").read_text().splitlines()
    logs = (
        (ROOT / "splitprice/split.log")
        .read_text()
        .split("split, center, weights 4 ")[1]
        .splitlines()
    )
    base = next(int(l.split()[-1]) for l in logs if l.startswith("price and losses"))
    scale, loss, tail = next(
        tuple(map(int, l.split()[-3:]))
        for l in logs
        if l.startswith("multiplier in ppm")
    )
    corrections = next(
        tuple(map(int, l.split()[-4:]))
        for l in logs
        if l.startswith("cell corrections")
    )
    for code, test in (
        (0, "rank-4"),
        (0, "even-free"),
        (2, "both-free"),
        (2, "twin-free"),
        (2, "twin-fixed"),
        (3, "even-free"),
    ):
        prefix = (
            f"{'triple' if code >= 2 else 'pairs'} even {bool(code % 2)} test {test} "
        )
        lines = [l.split(" response ")[1] for l in response if l.startswith(prefix)]
        assert len(lines) == 1
        old = int(lines[0].split()[0])
        cost = ceil(Fraction(old * scale, 10**6)) + loss + corrections[code]
        joint = base + old + tail + corrections[code]
        assert joint < 4_000_000
        print(prefix, "whole reference", old, "split response", cost, "joint", joint)
    covered = [p for p in PERIODS if p <= 20 or p == 32]
    assert len(covered) == 16
    print("covered periods", *covered)


if __name__ == "__main__":
    leading()
    placements()
    prices()
