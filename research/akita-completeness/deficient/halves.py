from collections import Counter
from itertools import product

from raw_mates import mate

q = 2**32 - 99
roots = (983270775, q - 983270775)
assert (2**32) ** 16384 < 2 * q**16384
for eta, sigma in product(roots, repeat=2):
    assert eta**2 % q == sigma**2 % q == q - 1
    assert pow(sigma, 16, q) == 1 and eta != 1
    grid = range(-8, 8)
    counts = Counter(
        (a + sigma * b + eta * (c + sigma * d)) % q
        for a, b, c, d in product(grid, repeat=4)
    )
    assert len(counts) == 31**2 and max(counts.values()) == 16**2
    print("roots", eta, sigma, "states", len(counts), "peak", max(counts.values()))
assert (1 << (450 + 1 + 3645)) <= 16**1024
for eta, sigma in product(roots, repeat=2):
    assert (1 - sigma * sigma) % q == 2
positions = [(i, mate(i)) for i in range(64)]
assert all(b == a + 64 for a, b in positions)
assert sorted(x for p in positions for x in p) == list(range(128))
for n in range(9):
    for f, g in product(range(n + 1), repeat=2):
        for u, v in product(range(3), repeat=2):
            D = f + g + max(u, v)
            a, b = 4 * D - f - u, 4 * D - g - v
            assert min(a, b) >= 0 and a + b == 8 * D - f - u - g - v
print("pairing, grid comparison and sign split verified")
