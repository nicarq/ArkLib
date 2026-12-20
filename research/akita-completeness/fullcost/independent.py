from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from sys import path

ROOT = Path(__file__).resolve().parents[1]
path.insert(0, str(ROOT))
from fullrankearly import check as early
from price import cases, t
from placements import EDGE, C, SLOPE

if not __debug__:
    raise RuntimeError("Use assertions.")


def partitions(n, m=1):
    if n == 0:
        yield ()
    for x in range(m, n + 1):
        for part in partitions(n - x, x):
            yield (x, *part)


def inclusion():
    left = 2**98
    terms = []
    forced = set()
    for end in reversed(range(128)):
        k = 31 - len(forced)
        if k and comb(end, k) <= left:
            terms.append((end, k, forced.copy()))
            left -= comb(end, k)
            forced.add(end)
        if not left:
            break
    assert left == 0 and sum(comb(m, k) for m, k, _ in terms) == 2**98

    def residue(r):
        total = 0
        for m, k, extra in terms:
            inside = len(range(r, m, 4))
            other = sum(j % 4 == r for j in extra)
            total += other * comb(m, k) + inside * comb(m - 1, k - 1)
        return F(total, 2**98)

    p = [residue(i) for i in range(4)]
    assert sum(p) == 31
    assert C * (62 - min(p)) <= SLOPE
    assert SLOPE - F(1, 10**6) < C * (62 - min(p))
    z = F(246, 1000)
    for k in range(1, 5):
        assert sum(comb(m - k, d - k) for m, d, _ in terms if d >= k) <= 2**98 * z**k
    b = [
        F(sum(comb(m - i, k - i) for m, k, _ in terms if m >= 121 and k >= i), 2**98)
        for i in range(5)
    ]
    assert min(192 * prod(b[i] for i in s) for s in partitions(4)) >= F(3, 5)
    variance = F(1, 2**98) * sum(
        comb(32, k) * comb(96, 31 - k) * (F(k) - F(31, 4)) ** 4 for k in range(32)
    )
    assert (
        variance < F(31, 10) ** 4
        and (F(31, 10) + max(abs(a - F(31, 4)) for a in p)) ** 4 <= 147
    )
    assert C**4 * 147 * (28672 * 60 * 14336) ** 2 < 14**4
    for s in (0, 1):
        for adjacent in (0, 1 - s):
            x, y = F(s, 16), F(adjacent, 16)
            coeff = 256 * (z**2 * x + 6 * z**3 * y + 3 * z**4 * (1 - x - 2 * y))
            coeff += 3 * (256 * z**4 * (3 - 2 * x - 4 * y) - F(3, 5))
            assert coeff < EDGE**4
    print(
        "colex layers, support partitions and edge constants",
        len(terms),
        len(list(partitions(4))),
        EDGE,
    )


def rank_family():
    root = early.identity()
    changed = {34 + 40 * k for k in range(23)}
    involved = changed | {i - 1 for i in changed}
    assert len(involved) == 46 and min(involved) > 27 and max(involved) < 1024
    assert not involved & set(early.SPECIAL)
    assert all(root[i] not in early.C for i in involved)
    for i in changed:
        root[i] = root[i - 1]
    assert len(set(root.values())) == 1001
    assert all(
        -t.Q // 2 < sign * 128 ** (root[i] % 5) < t.Q // 2
        for i in changed
        for sign in (-1, 1)
    )
    early_span = set()
    by_column = defaultdict(list)
    smallest = 2048
    for r in range(65, 110):
        ranges = defaultdict(list)
        for c in range(256):
            u = 256 * r + c - 16768
            if 0 <= u < 1024 * 11:
                i, slot = divmod(u, 11)
                by_column[c].append(root[i])
                ranges[i].append(slot)
        whole = {root[i] for i, v in ranges.items() if len(v) == 11}
        if r <= 108:
            h = 2 * len(whole - early_span)
            smallest = min(smallest, 32 * h - 6 * r)
            assert 32 * h > 6 * r
        early_span.update(root[i] for i in ranges)
    assert len(by_column) == 256
    assert all(len(set(x)) == len(x) == 44 for x in by_column.values())
    bad = list(by_column[0])
    bad[-1] = bad[0]
    assert len(set(bad)) < 44
    print(
        "signed choices, least rank and late rank margin",
        3**23,
        len(set(root.values())),
        smallest,
    )


def terms():
    seq = []
    groups = Counter()
    for _ in range(256):
        seq += list("L" * 16 + "M" * 16 + "H" * 16)
    seq += list("S" * (32 * 60) + "E" * (32 * 5) + "D" * (32 * 45))
    seq += list("T" * (128 * 109) + "F" * 128)
    seq += list("F" * 240 + "B" * 320 + "F" * 16 + "B" * 64 + "F" * 8 + "Z" * 184)
    assert len(seq) == 30 * 1024
    for mode in ("eleven", "split", "twelve", "all"):
        groups.clear()
        removed = set()
        for block in range(16, 29):
            for u in range(1024):
                r = (block * 1024 + u - 15808) // 128
                if r == 60 and block == 22:
                    removed.update((3 * u + d) % 512 for d in range(3))
        for v in range(512):
            column = (3 * v + 2) % 512
            selection = set(range(16, 29))
            if mode != "all":
                selection.remove(23)
            if mode == "eleven" or (mode == "split" and column in removed):
                selection.remove(22)
            cells = Counter(
                letter
                for k, letter in enumerate(seq[v::512])
                if k // 2 not in selection
            )
            band = sum(column >= x for x in (80, 240, 272))
            row = tuple(cells[key] for key in "LMHSEDTBFZ")
            assert sum(row) == 60 - 2 * len(selection)
            groups[band, row] += 1
        assert groups == cases(mode)
        print("forward integration shapes", mode, len(groups), sum(groups.values()))


def moments():
    for n in (22, 24, 26):

        def recur(mean):
            v = [1, 4760 * n + mean]
            for i in range(1, 80):
                v.append(
                    ((2 * i + n) * 4760 + mean) * v[i]
                    - i * (i + n - 1) * 4760**2 * v[i - 1]
                )
            return v

        central, peak = recur(0), recur(n * 3584)
        for i in range(4, 81, 2):
            assert t.new_moments(i, n) == peak[i] + 63 * central[i]
        assert (
            416
            * (
                sum(v**4 for v in range(-8, 8)) * 16
                - sum(v**2 for v in range(-8, 8)) ** 2
            )
            == 157352 * 256
        )
    print("independent moments for 22, 24 and 26 cells", 3 * 39)


if __name__ == "__main__":
    inclusion()
    rank_family()
    terms()
    moments()
