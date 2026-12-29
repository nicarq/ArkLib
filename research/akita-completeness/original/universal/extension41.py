from extension import fresh

assert __debug__
W = {i for i in range(2, 150) if fresh(2 * i) and fresh(2 * i + 1)}
Q = set(range(2, 256)) - W
assert len(W) == 63
assert len(Q & set(range(130, 254))) == 112
assert len(Q & set(range(4, 126))) == 76
assert len(Q & set(range(4, 254))) == 189
assert len(Q & set(range(4, 254)) - set(range(129, 141))) >= 177
d = 511 + 2047 + 511 + 2044 + 120 * 128 + 2 * 128 + 4 * 255
assert d == 21749
assert min(4 * ((len(W) - 41) * 1024 * s - d) - 2048 * s for s in (1, 2)) >= 1068
print("rank loss at most 41")
