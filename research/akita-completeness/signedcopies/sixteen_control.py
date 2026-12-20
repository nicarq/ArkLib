from itertools import product
from pathlib import Path
from random import Random

Q = 2**32 - 99
PERIODS = (0, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20)


def rank(rows):
    basis = {}
    for source in rows:
        v = source.copy()
        while v:
            p = min(v)
            if p not in basis:
                scale = pow(v[p], -1, Q)
                basis[p] = {j: scale * x % Q for j, x in v.items()}
                break
            scale = v[p]
            for j, x in basis[p].items():
                value = (v.get(j, 0) - scale * x) % Q
                if value:
                    v[j] = value
                else:
                    v.pop(j, None)
    return len(basis)


def incidence(p, columns):
    return [
        dict.fromkeys((j for j in columns if j % step == i), 1)
        for step in (6 * p or 1, 22)
        for i in range(step)
    ]


def slopes():
    result = [[{} for _ in range(12)] for _ in range(11)]
    for label in range(1024):
        for slot in range(11):
            row, col = divmod(16768 + 11 * label + slot, 256)
            if row <= 76:
                result[slot][row - 65][col] = label % 16
            if 77 <= row <= 108:
                assert result[slot][1 + (row - 66) % 11][col] == label % 16
    return result


def check_signs():
    masks = {0, 0x5555, 2, 0x5557, 0x7FFF, 0x3333, 0x7777, 0x550, 0x101}
    for i in range(15):
        masks.update([1 << i, (1 << i) ^ 0x5555])
    rng = Random(20261220)
    masks.update(rng.randrange(32768) for _ in range(14))
    placement = slopes()
    count = 0
    for p in PERIODS:
        a_set = {*range(53, 128), *range(195, 216), *range(224, 256)}
        k_set = set(range(153, 180))
        if p == 20:
            phases = {256 * r % (6 * p) for r in range(60)}
            assert len(phases) == 15
            k_set = set(range(153, 184))
            a_set -= set(range(64, 117))
            assert len({j % 22 for j in a_set}) == 22
            assert len(k_set) > len(phases) + 12
        else:
            inc = rank(incidence(p, a_set | k_set)) - rank(incidence(p, a_set))
            assert inc == {17: 1, 18: 8, 19: 14}.get(p, 0)
            assert len(k_set) > inc + 12 + (0 if p else 3)
        for a in range(4):
            h = {64 * a + j for j in range(4, 12)}
            c = {j for j in range(16, 256) if j // 64 != a or j % 64 >= 53}
            c -= set(range(216, 224))
            if p == 20 and a <= 1:
                assert (a_set | k_set) <= c
            for mask in sorted(masks):
                allowed = c - {181} if p == 0 and a == 2 and mask in (2, 0x5557) else c
                base = incidence(p, allowed)
                r = rank(base)
                assert rank(incidence(p, allowed | h)) == r
                possible = 12
                if mask in (0, 0x5555):
                    possible = 1
                if not p:
                    active = 1
                    for template in range(1, 12):
                        tags = {
                            (j % 22, mask >> label & 1)
                            for sl in placement
                            for j, label in sl[template].items()
                            if j in allowed | h
                        }
                        active += len(tags) != len({pos for pos, _ in tags})
                    possible = active + 3
                for slot in reversed(placement):
                    rows = [
                        {
                            j: 1 - 2 * (mask >> label & 1)
                            for j, label in row.items()
                            if j in allowed
                        }
                        for row in slot
                    ]
                    if r + possible - rank(base + rows) <= (4 if a else 3) + (
                        p == 20 and a == 1
                    ):
                        break
                else:
                    raise ValueError((p, a, mask))
                count += 1
    print(count, "mask and geometry checks by direct row reduction")


def costs():
    for slot in range(11):
        plane = min(i % 11 for i in range(8 * slot, 8 * slot + 8))
        assert plane <= 3
        n = 8**plane
        upper = (Q + 8 * n - 1) // (8 * n)
        assert 96 * (2 * n * (upper + 2)) ** 256 << 500 < Q**256
    for budget, union in [(3, 16384), (4, 0)]:
        costs = 2047 + 511 * 5 + 255 + (255 if budget == 3 else 2048)
        assert Q**64 * 16 ** (2048 * budget + costs) << (union + 2000) < Q**2048
    assert 251 * (2**16 + 2 + 3) < 250 * 2**20
    print("plane losses below 2^-500, individual list prices below 2^-2000")


def repairs():
    periodic = {j for n in PERIODS[1:] for j in range(1, n + 1) if n % j == 0}
    special = {1, 2, 4, 8, 16, 32, 64, 128}
    assert set(range(1, 21)) <= periodic | special
    for n, j in product(periodic | special, range(256)):
        for pos in (j, j + 704):
            match = min(k for k in range(1408, 1664) if k % n == pos % n)
            assert pos < 1408 <= match < 2560
        if n in special:
            assert 3 * 256 % (6 * n) == 0
    for start in range(256, 2560 - 26):
        rows = {pos // 256 for pos in range(6 * start, 6 * (start + 27))}
        assert len(rows) <= 2
    for offset in (704, 880):
        assert offset % (16 * 11) == 0
        assert 640 <= offset and offset + 255 < 1408
    assert 880 - 704 > 27
    print("periodic and exterior localized corrections pass")


def coverage():
    seen = set()
    total = 0
    for line in Path(__file__).with_name("sixteen.log").read_text().splitlines():
        p, a, *counts = map(int, line.split())
        assert len(counts) == 12 and sum(counts) == 32768 and min(counts) >= 0
        assert counts[-1] == (2 if (p, a) == (0, 2) else 0)
        seen.add((p, a))
        total += sum(counts)
    assert seen == set(product(PERIODS, range(4))) and total == 1441792
    print(total, "orientation and geometry cases in the primary log")


if __name__ == "__main__":
    coverage()
    repairs()
    costs()
    check_signs()
