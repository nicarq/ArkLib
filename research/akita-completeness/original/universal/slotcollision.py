from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
assert 2 * 30**2 < q


def run_counts():
    yield F(1)
    values = {0: 1}
    for n in range(1, 7):
        new = {}
        for x, a in values.items():
            for d in range(-7, 8):
                z = 8 * x + d
                new[z] = max(new.get(z, 0), a * (8 - abs(d)))
        values = new
        yield F(sum(new.values()), 64**n)


prices = list(run_counts())
for j in range(11):
    groups = [divmod(8 * j + k, 11) for k in range(8)]
    active = {g for g, k in groups}
    assert len(active) <= 2 and len({g % 4 for g in active}) == len(active)
    cost = F(1)
    for g in active:
        low = [k for a, k in groups if a == g and k < 10]
        if not low:
            continue
        n = len(low)
        m = 9 - max(low)
        shift = F(5, 4) if m == 0 else 1 + F(1, 2 * 8**m)
        cost *= prices[min(n, 6)] * prices[max(0, n - 6)] * shift
    assert cost**256 * F(2**32, q) ** 1024 < F(1, 2**430)
    print(j, float(cost))


def match(groups, dropped):
    owner = {}

    def assign(i, seen):
        for j in groups[i]:
            if j == dropped or j in seen:
                continue
            seen.add(j)
            if j not in owner or assign(owner[j], seen):
                owner[j] = i
                return True
        return False

    return all(assign(i, set()) for i in range(len(groups)))


for row in range(23, 29):
    first = 256 * (4 + 8 * (row - 16)) - 16768
    slots = {}
    for i in range(9):
        for c in range(256):
            index = first + i * 256 + c
            if index >= 0:
                slots.setdefault(index // 11, []).append(c)
    assert len(slots) <= 211
    groups = [v for g, v in slots.items() if g != 802 or row != 28]
    for dropped in range(256):
        assert match(groups, dropped)
    if row == 28:
        assert slots[802] == [0]
        for dropped in range(1, 256):
            assert match(list(slots.values()), dropped)
    print(row, len(slots))
    for mask in range(1, 15):
        restricted = [
            [j for j in group if mask >> (j // 64) & 1] for group in slots.values()
        ]
        assert match([g for g in restricted if g], -1)

assert 6 * 2 * 16 < 2**16
