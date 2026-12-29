from functools import cache

assert __debug__
q = 2**32 - 99
assert q**1024 > 2**32767


def check(row):
    touch, whole = [], []
    start = 4 + 8 * (row - 16)
    for t in range(start, start + 9):
        a = t * 256 - 16768
        touch.append(set(range(max(0, a // 11), 1 + (a + 255) // 11)))
        whole.append(set(range(max(0, (a + 10) // 11), (a + 256) // 11)))
    union = set.union(*touch)
    assert max(map(len, touch)) <= 25
    assert len(union) <= 211

    def inside(g, left, right):
        return sum(left <= 16768 + 11 * g + j < right for j in range(11))

    assert sum(inside(g, start * 256, (start + 9) * 256) < 11 for g in union) <= 2
    sparse = {g for g in union if inside(g, (start + 1) * 256, (start + 8) * 256) <= 1}
    assert len(sparse) <= 48
    assert sparse <= touch[0] | touch[8]
    for i in (0, 8):
        assert len(sparse - whole[i]) <= 26
        assert len(sparse & (touch[i] - whole[i])) <= 2

    @cache
    def touched(mask):
        return set.union(*(touch[i] for i in range(9) if mask >> i & 1))

    states = {(1 << i, 2): 2 * len(touch[i]) for i in range(1, 8)}
    near = 0
    worst = 0
    for k in range(1, 10):
        following = {}
        for (mask, h), upper in states.items():
            used = touched(mask)
            rest = [i for i in range(9) if not (mask >> i & 1)]
            omitted = 2 * len(union - used - set().union(*(whole[i] for i in rest)))
            steps = [
                (i, len(used | touch[i]), 2 * len(touch[i] - used - whole[i]))
                for i in rest
            ]
            for g in range(upper + 1):
                loss = 2 * len(used) - g
                exterior = (
                    g
                    + omitted
                    + sum(
                        (6144 * ((loss + r) // 2 + k) + 499) // 32767
                        for _, _, r in steps
                    )
                )
                worst = max(worst, exterior / h)
                assert exterior < 40 * h
                if exterior < 32 * h:
                    continue
                near += 1
                total = (
                    2 * len(used)
                    + omitted
                    + sum(
                        (3072 * (loss + r + 2 * k) + 499) // (32767 - 3072)
                        for _, _, r in steps
                    )
                )
                for rank in range(1 + (total - 32 * h) // 24):
                    assert rank <= 9
                    assert 32767 * (32 * h + 24 * rank - 50 * rank - 4) >= (
                        6144 * 13 * rank * (9 - rank) + 500
                    )
            for i, n, r in steps:
                for z in range(2 * (n - len(used)) + 1):
                    both = 32767 * (z - r) - 6144 * (min(n, 2 * n - upper - z) + k)
                    gain = 2 if 0 < i < 8 and both >= 500 else 1
                    key = mask | 1 << i, h + gain
                    following[key] = max(following.get(key, 0), upper + z)
        states = following
    print(row, near, worst)


for row in range(23, 29):
    check(row)
for h in range(1, 17):
    d = 8 * h - 1
    assert max(4096 * d + 2049, 8192 * (d // 2) + 4096) + 1 <= 32767 * h - 2000
for exterior in range(32, 97):
    for total in range(exterior, 97):
        loss = total - exterior
        if total >= 64:
            assert 32767 * (total - 52) - 6144 * 56 >= 500
        elif total >= 56:
            assert exterior < 64
            assert 32767 * (total - 52) - 6144 * (loss // 2 + 1) >= 500
        else:
            assert 32767 * (exterior // 2 - 4) - 6144 * loss >= 500
            assert max(0, 6 - exterior // 8) + max(0, 4 - loss // 6) >= 3
assert 6 * (512 + 18) < 2**12
