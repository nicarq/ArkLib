q = 2**32 - 99
D = 2048
assert __debug__
assert q**D > 2**65535 and 88**20 < q**5
prices = {}


def record(name, b):
    prices[name] = min(prices.get(name, b), b)


omit = set()
for k in range(224, 352):
    hits = [
        (r * 1024 + k - 15808) // 128
        for r in range(30)
        if 15808 <= r * 1024 + k < 29888
    ]
    target = [t for t in hits if t >= 65]
    assert len(target) == 5 and min(target) >= 66 and max(target) <= 108
    assert target == list(range(target[0], target[0] + 40, 8))
    a = (k - 224) % 16 * 128
    x = ((k - 448) % 128 // 16 * 256) + 128 * (k % 2)
    relevant = range(a + 1, a + 129) if a < 1024 else range(max(D - a - 128, 1), D - a)
    for ext in [0, 1]:
        f = sum(i < 65 and (ext or i < 33 or i >= 60) for i in hits)
        g = 2047 + (1 - ext) * 2048 + 128 * f
        for r in relevant:
            if r >= 650:
                record("difference", 3 * (11 * r - g) - 2049 - 32 * 128)
                continue
            record("all units", 3 * (11 * (D - r) - g) - 2049 - 32 * 128 * 6)
            record("constant lost", 3 * (10 * (D - r) - g) - 2049 - 32 * 128 * 5)
            record("primitive solved", 3 * (10 * 1024 - g) - 2049 - 32 * 128)
            overlap = x < r if a < 1024 else x + 127 >= D - r
            if not overlap:
                continue
            if min(relevant) < 256:
                omit.add(k)
                continue
            choices = r - min(relevant)
            rank = (8 + ext) * r - 128 * f
            record("deep", 3 * rank - 2049 - 32 * choices)
print(prices, sorted(omit))
assert omit == {318, 319, 320, 321} and min(prices.values()) >= 1100
