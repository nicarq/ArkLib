from fractions import Fraction
from pathlib import Path

Q = 2**32 - 99
A = set(range(32, 128)) | set(range(195, 256))
K = set(range(153, 184))


def graph_rank(edges, n, m):
    parent = list(range(n + m))

    def find(k):
        while k != parent[k]:
            parent[k] = parent[parent[k]]
            k = parent[k]
        return k

    added = 0
    for p in sorted(edges):
        x = find(p % n)
        y = find(n + p % m)
        if x != y:
            parent[x] = y
            added += 1
    return added


def periods():
    for R, maximum in [(1, 21), (2, 21), (4, 20), (8, 13)]:
        dimensions = []
        budgets = []
        for P in range(1, maximum + 1):
            n, m = 6 * P, 11 * R
            d = len(K) - graph_rank(A | K, n, m) + graph_rank(A, n, m)
            assert d >= 2
            dimensions.append(d)
            for a in range(4):
                extra = set(range(64 * a, 64 * a + 53)) | set(range(216, 224))
                H = set(range(64 * a + 4, 64 * a + 12))
                costs = {}
                for lower in (16, 4):
                    C = set(range(lower, 256)) - extra
                    costs[lower] = graph_rank(C | H, n, m) - graph_rank(C, n, m)
                if a == 0:
                    assert costs[16] == 0
                elif costs[16] > 2:
                    assert costs[4] == 0
                if costs[16]:
                    budgets.append((P, a, costs[16], costs[4]))
        print(f"sign period {R}, digit periods 1..{maximum}, minimum {min(dimensions)}")
        print("nonzero g16 (period, row, g16, g4)", budgets)


def intervals():
    worst = 31
    variations = []
    for a in range(4):
        H = {64 * a + k for k in range(4, 12)}
        C = {k + 88 if a < 2 else k - 88 for k in H}
        assert not C & set(range(64 * a, 64 * a + 64))
        assert min(C) >= 32 and max(C) < 216
        if a == 0:
            assert max(C) < 128
        variations.append(H | C)
    for start in range(2560 - 26):
        support = set(range(start, start + 27))
        available = {k for k in K if k not in support and k - 88 not in support}
        worst = min(worst, len(available))
        assert all(k - 88 in A for k in available)
        touched = set()
        by_target = [set() for _ in variations]
        for index in range(6 * start, 6 * (start + 27)):
            r, c = divmod(index, 256)
            touched.add(r)
            for j, tested in enumerate(variations):
                if c in tested:
                    by_target[j].add(r)
        assert len(touched) <= 2
        assert all(len(rows) <= 1 for rows in by_target)
    assert worst == 4
    print(f"interval starts {2560 - 26}, minimum usable pairs {worst}")


def layout():
    for k in K:
        for j in range(2048):
            bit, word = divmod(k * 2048 + j - (128 * 2048 + 50688), 2048)
            band, c = divmod(word, 256)
            assert bit == k - 153 + (j >= 1536)
            assert c == j % 256
            assert band == (2 + j // 256) % 8
    assert 8 * 2048 == 16384
    assert 15808 + 109 * 128 == 29 * 1024 + 4 * 16
    assert 8 * (109 - 82) == 216
    print("B bits and last T1 placements verified")


def budget():
    assert 2 ** (32 * 2048) < 2 * Q**2048
    first = sum(Fraction(4 * Q**r, 8 ** (80 * r - 2048)) for r in [128, 256])
    assert first * 2**20000 < 1
    values = [
        (2048 + 2047 + 2 * 511, 0),
        (4095 + 2048 + 2047 + 5 * 511 + 2 * 255, 16384),
        (4095 + 3 * 2048 + 2047 + 5 * 511, 0),
        (4096 + 2047 + 5 * 511 + 2 * 255, 16384),
        (4 * 2048 + 2047 + 5 * 511 + 255, 0),
        (4096 + 2047 + 5 * 511 + 2 * 255, 24576),
    ]
    for d, b in values:
        bill = Fraction(
            2**b * (Q**128 * 16**d + 2 * Q**64 * 256 ** (d // 2)), (Q - 1) * Q**2048
        )
        assert bill * 2**63 < 1
        print(
            "D",
            d,
            "guessed",
            b,
            "upper bound 2^-",
            bill.denominator.bit_length() - bill.numerator.bit_length() - 1,
            sep=" ",
        )
    total = Fraction(251, 250) * (
        first + 2 * Fraction(2**31, Q) ** 256 + 10 * Fraction(1, 2**63)
    )
    assert total * 2**59 < 1
    assert (total + Fraction(1, 2**63) + Fraction(3931, 10**15)) * 10**12 < 4
    print("tail selected loss <2^-59, all 300 <4 parts per trillion")
    reserve = Path(__file__).resolve().parents[1] / "repairclass/reserve.log"
    (costs,) = [
        line.split()[-2:]
        for line in reserve.read_text().splitlines()
        if line.startswith("fee and exceptions ")
    ]
    direct = sum(map(int, costs)) + 4000
    rounded = (direct + 999999) // 1000000
    assert rounded == 3704842
    print("joint reference and room in ppb", rounded, 4_000_000 - rounded)


if __name__ == "__main__":
    periods()
    intervals()
    layout()
    budget()
